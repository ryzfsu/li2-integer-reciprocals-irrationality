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
def q11EdgeS001G033082F02U : Rat := ((24569417627367228400829 : Rat) / 5015923749837104605000)
def q11EdgeS001G033082F02LogArgument : Rat := ((604073811230587288313463464723941424687887241 : Rat) / 25159491064179920738934272409712206025000000)
def q11EdgeS001G033082F02AtanArgument : Rat := ((24569417627367228400829 : Rat) / 646164594050000000000)
theorem q11EdgeS001G033082F02U_exact : q11EdgeS001G033082X + frequencyEdge 2 = q11EdgeS001G033082F02U := by
  have hBridge1 : q11EdgeS001G033082X = N3.frac (12029608252774466888329) (5015923749837104605000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029608252774466888329 : Int) * 2 + (5 : Int) * 5015923749837104605000) * (5015923749837104605000 : Int) = (24569417627367228400829 : Int) * 5015923749837104605000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G033082X + frequencyEdge 2) = N3.frac (24569417627367228400829) (5015923749837104605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G033082F02U = N3.frac (24569417627367228400829) (5015923749837104605000) := rfl
  have hInt9 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24569417627367228400829 : Int) * 5015923749837104605000 = (24569417627367228400829 : Int) * 5015923749837104605000 := rfl
  have hBridge12 : (q11EdgeS001G033082X + frequencyEdge 2) = q11EdgeS001G033082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G033082F02LogArgument_exact : q11EdgeS001G033082F02U ^ 2 + q11EdgeS001G033082Y ^ 2 = q11EdgeS001G033082F02LogArgument := by
  have hBridge1 : q11EdgeS001G033082F02U = N3.frac (24569417627367228400829) (5015923749837104605000) := rfl
  have hInt2 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24569417627367228400829 : Int) * (24569417627367228400829 : Int) * (25159491064179920738934272409712206025000000 : Int) = (603656282547983487018060964723941424687887241 : Int) * 5015923749837104605000 * 5015923749837104605000 := rfl
  have hBridge6 : (q11EdgeS001G033082F02U * q11EdgeS001G033082F02U) = N3.frac (603656282547983487018060964723941424687887241) (25159491064179920738934272409712206025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F02U ^ 2) = (q11EdgeS001G033082F02U * q11EdgeS001G033082F02U) := pow_two q11EdgeS001G033082F02U
  have hBridge8 : (q11EdgeS001G033082F02U ^ 2) = N3.frac (603656282547983487018060964723941424687887241) (25159491064179920738934272409712206025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((603656282547983487018060964723941424687887241 : Int) * 1006379642567196829557370896388488241 + (16701147304152051816100000000000000 : Int) * 25159491064179920738934272409712206025000000) * (25159491064179920738934272409712206025000000 : Int) = (604073811230587288313463464723941424687887241 : Int) * 25159491064179920738934272409712206025000000 * 1006379642567196829557370896388488241 := rfl
  have hBridge21 : ((q11EdgeS001G033082F02U ^ 2) + (q11EdgeS001G033082Y ^ 2)) = N3.frac (604073811230587288313463464723941424687887241) (25159491064179920738934272409712206025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G033082F02LogArgument = N3.frac (604073811230587288313463464723941424687887241) (25159491064179920738934272409712206025000000) := rfl
  have hInt23 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (604073811230587288313463464723941424687887241 : Int) * 25159491064179920738934272409712206025000000 = (604073811230587288313463464723941424687887241 : Int) * 25159491064179920738934272409712206025000000 := rfl
  have hBridge26 : ((q11EdgeS001G033082F02U ^ 2) + (q11EdgeS001G033082Y ^ 2)) = q11EdgeS001G033082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G033082F02AtanArgument_exact : q11EdgeS001G033082F02U / q11EdgeS001G033082Y = q11EdgeS001G033082F02AtanArgument := by
  have hBridge1 : q11EdgeS001G033082F02U = N3.frac (24569417627367228400829) (5015923749837104605000) := rfl
  have hBridge2 : q11EdgeS001G033082Y = N3.frac (129232918810000000) (1003184749967420921) := rfl
  have hInt3 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003184749967420921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (129232918810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24569417627367228400829 : Int) * 1003184749967420921 * (646164594050000000000 : Int) = (24569417627367228400829 : Int) * 5015923749837104605000 * (129232918810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G033082F02U / q11EdgeS001G033082Y) = N3.frac (24569417627367228400829) (646164594050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G033082F02AtanArgument = N3.frac (24569417627367228400829) (646164594050000000000) := rfl
  have hInt10 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24569417627367228400829 : Int) * 646164594050000000000 = (24569417627367228400829 : Int) * 646164594050000000000 := rfl
  have hBridge13 : (q11EdgeS001G033082F02U / q11EdgeS001G033082Y) = q11EdgeS001G033082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G033082F02LogK : Int := 5
def q11EdgeS001G033082F02LogDown : Rat := ((824969712459 : Rat) / 1099511627776)
def q11EdgeS001G033082F02LogUp : Rat := ((206242428115 : Rat) / 274877906944)
def q11EdgeS001G033082F02LogY : Rat := ((-274541915317 : Rat) / 1924481340235)
theorem q11EdgeS001G033082F02LogK_exact : logRed q11EdgeS001G033082F02LogArgument = q11EdgeS001G033082F02LogK := by
  have hBridge1 : q11EdgeS001G033082F02LogArgument = N3.frac (604073811230587288313463464723941424687887241) (25159491064179920738934272409712206025000000) := rfl
  have hInt2 : (25159491064179920738934272409712206025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2289472840181842392246011096185939417866361 : Int) * 604073811230587288313463464723941424687887241 + (-54969736102753807485826570560966700265043967 : Int) * 25159491064179920738934272409712206025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G033082F02LogArgument.num = (604073811230587288313463464723941424687887241 : Int) ∧ q11EdgeS001G033082F02LogArgument.den = (25159491064179920738934272409712206025000000 : Nat) := N3.canonical hInt2 (2289472840181842392246011096185939417866361) (-54969736102753807485826570560966700265043967) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 604073811230587288313463464723941424687887241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (604073811230587288313463464723941424687887241 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 604073811230587288313463464723941424687887241 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25159491064179920738934272409712206025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25159491064179920738934272409712206025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25159491064179920738934272409712206025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (402551857026878731822948358555395296400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (604073811230587288313463464723941424687887241 : Int) * 1 * (402551857026878731822948358555395296400000000 : Int) = (604073811230587288313463464723941424687887241 : Int) * 25159491064179920738934272409712206025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G033082F02LogArgument / pow2z (4 : Int)) = N3.frac (604073811230587288313463464723941424687887241) (402551857026878731822948358555395296400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (402551857026878731822948358555395296400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 402551857026878731822948358555395296399999999 rfl
  have hInt41 : (4 : Int) * 402551857026878731822948358555395296400000000 < (604073811230587288313463464723941424687887241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202014005584246937648596959950243088463661722 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G033082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G033082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G033082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 604073811230587288313463464723941424687887241 : Int) - (Nat.log2 25159491064179920738934272409712206025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G033082F02LogArgument (4) he hBridge42
theorem q11EdgeS001G033082F02LogDown_exact : rdn (q11EdgeS001G033082F02LogArgument / pow2z q11EdgeS001G033082F02LogK) = q11EdgeS001G033082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G033082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G033082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G033082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082F02LogArgument = N3.frac (604073811230587288313463464723941424687887241) (25159491064179920738934272409712206025000000) := rfl
  have hInt10 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (805103714053757463645896717110790592800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (604073811230587288313463464723941424687887241 : Int) * 1 * (805103714053757463645896717110790592800000000 : Int) = (604073811230587288313463464723941424687887241 : Int) * 25159491064179920738934272409712206025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082F02LogArgument / pow2z q11EdgeS001G033082F02LogK) = N3.frac (604073811230587288313463464723941424687887241) (805103714053757463645896717110790592800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (805103714053757463645896717110790592800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (824969712459 : Int) * 805103714053757463645896717110790592800000000 ≤ (604073811230587288313463464723941424687887241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 393927001509475324824609748677257407051606016 rfl
  have hInt18 : (604073811230587288313463464723941424687887241 : Int) * 1099511627776 < ((824969712459 : Int)+1) * 805103714053757463645896717110790592800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 411176712544282138821286968433533185748393983 rfl
  have hBridge19 : (rdn (q11EdgeS001G033082F02LogArgument / pow2z q11EdgeS001G033082F02LogK)) = N3.frac (824969712459) 1099511627776 := root129_rdn_cert (824969712459 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G033082F02LogDown = N3.frac (824969712459) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (824969712459 : Int) * 1099511627776 = (824969712459 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G033082F02LogArgument / pow2z q11EdgeS001G033082F02LogK)) = q11EdgeS001G033082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G033082F02LogUp_exact : rup (q11EdgeS001G033082F02LogArgument / pow2z q11EdgeS001G033082F02LogK) = q11EdgeS001G033082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G033082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G033082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G033082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082F02LogArgument = N3.frac (604073811230587288313463464723941424687887241) (25159491064179920738934272409712206025000000) := rfl
  have hInt10 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (805103714053757463645896717110790592800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (604073811230587288313463464723941424687887241 : Int) * 1 * (805103714053757463645896717110790592800000000 : Int) = (604073811230587288313463464723941424687887241 : Int) * 25159491064179920738934272409712206025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082F02LogArgument / pow2z q11EdgeS001G033082F02LogK) = N3.frac (604073811230587288313463464723941424687887241) (805103714053757463645896717110790592800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (805103714053757463645896717110790592800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((824969712460 : Int)-1) * 805103714053757463645896717110790592800000000 < (604073811230587288313463464723941424687887241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393927001509475324824609748677257407051606015 rfl
  have hInt18 : (604073811230587288313463464723941424687887241 : Int) * 1099511627776 ≤ (824969712460 : Int) * 805103714053757463645896717110790592800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 411176712544282138821286968433533185748393984 rfl
  have hBridge19 : (rup (q11EdgeS001G033082F02LogArgument / pow2z q11EdgeS001G033082F02LogK)) = N3.frac (824969712460) 1099511627776 := root129_rup_cert (824969712460 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G033082F02LogUp = N3.frac (206242428115) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (824969712460 : Int) * 274877906944 = (206242428115 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G033082F02LogArgument / pow2z q11EdgeS001G033082F02LogK)) = q11EdgeS001G033082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G033082F02LogY_exact : logCoordinate q11EdgeS001G033082F02LogDown = q11EdgeS001G033082F02LogY := by
  have hBridge1 : q11EdgeS001G033082F02LogDown = N3.frac (824969712459) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((824969712459 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-274541915317 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G033082F02LogDown - (1 : Rat)) = N3.frac (-274541915317) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((824969712459 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1924481340235 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G033082F02LogDown + (1 : Rat)) = N3.frac (1924481340235) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1924481340235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1924481340235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-274541915317 : Int) * 1099511627776 * (1924481340235 : Int) = (-274541915317 : Int) * 1099511627776 * (1924481340235 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G033082F02LogDown - (1 : Rat)) / (q11EdgeS001G033082F02LogDown + (1 : Rat))) = N3.frac (-274541915317) (1924481340235) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G033082F02LogDown = ((q11EdgeS001G033082F02LogDown - (1 : Rat)) / (q11EdgeS001G033082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G033082F02LogDown = N3.frac (-274541915317) (1924481340235) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G033082F02LogY = N3.frac (-274541915317) (1924481340235) := rfl
  have hInt23 : (1924481340235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1924481340235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-274541915317 : Int) * 1924481340235 = (-274541915317 : Int) * 1924481340235 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G033082F02LogDown = q11EdgeS001G033082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G033082F02LogH0 : Rat := ((486231093337348711483965991602669014111128580830060042092775053732892856523813878455962677050619724272745891093984812043011612 : Rat) / 482914538042385269150186144238273026186871202727274265875417184337091323159207572129959626410558303390012160410286171455078125)
def q11EdgeS001G033082F02LogH1 : Rat := ((44001747453366832133003451141345794959714439717806117453716878052039242021918877632141090398617326183 : Rat) / 130389575334412695340835623911702914621174214506815421012454411102178723186902490709990904022020703125)
def q11EdgeS001G033082F02LogH2 : Rat := ((7145181884047817741285380993054758216660858967256997841249279980719134069472 : Rat) / 35205900871835570971972687624377571254524833899637210639258902848947359328125)
def q11EdgeS001G033082F02LogH3 : Rat := ((1379822302688047596636017450586957160722142562303423 : Rat) / 9505786432839105073557736650733317527005110641833125)
def q11EdgeS001G033082F02LogH4 : Rat := ((41418272087433061321301876 : Rat) / 366659214462357481155667275)
def q11EdgeS001G033082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G033082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G033082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G033082F02LogP1 : Rat := ((75373263265926799210489 : Rat) / 3703628428912701829855225)
def q11EdgeS001G033082F02LogP2 : Rat := ((5681128815354710221997822049549733033727619121 : Rat) / 13716863539450368071511885498893676085144459800625)
def q11EdgeS001G033082F02LogP3 : Rat := ((428205217847373413621185488891568862057419168722380370275016500160169 : Rat) / 50802165760224489137045725287702123022402357719534214486665083476114515625)
def q11EdgeS001G033082F02LogP4 : Rat := ((32275224616653613151459566767468436428359254051652821579963835928786969480041677571244812641 : Rat) / 188152345359902879279705085009672315470669862203196855717827433047876945435645729740246614750390625)
def q11EdgeS001G033082F02LogP5 : Rat := ((2432689001997954140071497951317205450150734096365276672991416264105565707440673222091254622571537724269615526991449 : Rat) / 696846375241537184920903527039355016142671288206744972403199400197822977141713668297200038110473742265529813001855947265625)
def q11EdgeS001G033082F02LogP6 : Rat := ((183359708591716522637422678248151373137596481947153386484500444424714067042128824344926677216273542724963483798033958325408235602654108561 : Rat) / 2580860045929325446303082980903185421005746283987854824511263095630774088889427126631322826823809818733933331130451273263697254975875738828369140625)
theorem q11EdgeS001G033082F02LogH6_exact : hsum (q11EdgeS001G033082F02LogY ^ 2) 6 0 = q11EdgeS001G033082F02LogH6 := by
  have hBridge1 : q11EdgeS001G033082F02LogY = N3.frac (-274541915317) (1924481340235) := rfl
  have hInt2 : (1924481340235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1924481340235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3703628428912701829855225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-274541915317 : Int) * (-274541915317 : Int) * (3703628428912701829855225 : Int) = (75373263265926799210489 : Int) * 1924481340235 * 1924481340235 := rfl
  have hBridge6 : (q11EdgeS001G033082F02LogY * q11EdgeS001G033082F02LogY) = N3.frac (75373263265926799210489) (3703628428912701829855225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F02LogY ^ 2) = (q11EdgeS001G033082F02LogY * q11EdgeS001G033082F02LogY) := pow_two q11EdgeS001G033082F02LogY
  have hBridge8 : (q11EdgeS001G033082F02LogY ^ 2) = N3.frac (75373263265926799210489) (3703628428912701829855225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G033082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G033082F02LogH5_exact : hsum (q11EdgeS001G033082F02LogY ^ 2) 5 1 = q11EdgeS001G033082F02LogH5 := by
  have hBridge1 : q11EdgeS001G033082F02LogY = N3.frac (-274541915317) (1924481340235) := rfl
  have hInt2 : (1924481340235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1924481340235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3703628428912701829855225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-274541915317 : Int) * (-274541915317 : Int) * (3703628428912701829855225 : Int) = (75373263265926799210489 : Int) * 1924481340235 * 1924481340235 := rfl
  have hBridge6 : (q11EdgeS001G033082F02LogY * q11EdgeS001G033082F02LogY) = N3.frac (75373263265926799210489) (3703628428912701829855225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F02LogY ^ 2) = (q11EdgeS001G033082F02LogY * q11EdgeS001G033082F02LogY) := pow_two q11EdgeS001G033082F02LogY
  have hBridge8 : (q11EdgeS001G033082F02LogY ^ 2) = N3.frac (75373263265926799210489) (3703628428912701829855225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3703628428912701829855225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75373263265926799210489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3703628428912701829855225 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G033082F02LogY ^ 2) * q11EdgeS001G033082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G033082F02LogY ^ 2) * q11EdgeS001G033082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G033082F02LogY ^ 2) * q11EdgeS001G033082F02LogH6)) = q11EdgeS001G033082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082F02LogY ^ 2) 5 0 q11EdgeS001G033082F02LogH6 q11EdgeS001G033082F02LogH5 q11EdgeS001G033082F02LogH6_exact hBridge32
theorem q11EdgeS001G033082F02LogH4_exact : hsum (q11EdgeS001G033082F02LogY ^ 2) 4 2 = q11EdgeS001G033082F02LogH4 := by
  have hBridge1 : q11EdgeS001G033082F02LogY = N3.frac (-274541915317) (1924481340235) := rfl
  have hInt2 : (1924481340235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1924481340235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3703628428912701829855225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-274541915317 : Int) * (-274541915317 : Int) * (3703628428912701829855225 : Int) = (75373263265926799210489 : Int) * 1924481340235 * 1924481340235 := rfl
  have hBridge6 : (q11EdgeS001G033082F02LogY * q11EdgeS001G033082F02LogY) = N3.frac (75373263265926799210489) (3703628428912701829855225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F02LogY ^ 2) = (q11EdgeS001G033082F02LogY * q11EdgeS001G033082F02LogY) := pow_two q11EdgeS001G033082F02LogY
  have hBridge8 : (q11EdgeS001G033082F02LogY ^ 2) = N3.frac (75373263265926799210489) (3703628428912701829855225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082F02LogH4 = N3.frac (41418272087433061321301876) (366659214462357481155667275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3703628428912701829855225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40739912718039720128407475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75373263265926799210489 : Int) * (1 : Int) * (40739912718039720128407475 : Int) = (75373263265926799210489 : Int) * 3703628428912701829855225 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G033082F02LogY ^ 2) * q11EdgeS001G033082F02LogH5) = N3.frac (75373263265926799210489) (40739912718039720128407475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40739912718039720128407475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (366659214462357481155667275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40739912718039720128407475 + (75373263265926799210489 : Int) * 9) * (366659214462357481155667275 : Int) = (41418272087433061321301876 : Int) * 9 * 40739912718039720128407475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G033082F02LogY ^ 2) * q11EdgeS001G033082F02LogH5)) = N3.frac (41418272087433061321301876) (366659214462357481155667275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (366659214462357481155667275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (366659214462357481155667275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41418272087433061321301876 : Int) * 366659214462357481155667275 = (41418272087433061321301876 : Int) * 366659214462357481155667275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G033082F02LogY ^ 2) * q11EdgeS001G033082F02LogH5)) = q11EdgeS001G033082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082F02LogY ^ 2) 4 1 q11EdgeS001G033082F02LogH5 q11EdgeS001G033082F02LogH4 q11EdgeS001G033082F02LogH5_exact hBridge32
theorem q11EdgeS001G033082F02LogH3_exact : hsum (q11EdgeS001G033082F02LogY ^ 2) 3 3 = q11EdgeS001G033082F02LogH3 := by
  have hBridge1 : q11EdgeS001G033082F02LogY = N3.frac (-274541915317) (1924481340235) := rfl
  have hInt2 : (1924481340235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1924481340235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3703628428912701829855225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-274541915317 : Int) * (-274541915317 : Int) * (3703628428912701829855225 : Int) = (75373263265926799210489 : Int) * 1924481340235 * 1924481340235 := rfl
  have hBridge6 : (q11EdgeS001G033082F02LogY * q11EdgeS001G033082F02LogY) = N3.frac (75373263265926799210489) (3703628428912701829855225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F02LogY ^ 2) = (q11EdgeS001G033082F02LogY * q11EdgeS001G033082F02LogY) := pow_two q11EdgeS001G033082F02LogY
  have hBridge8 : (q11EdgeS001G033082F02LogY ^ 2) = N3.frac (75373263265926799210489) (3703628428912701829855225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082F02LogH3 = N3.frac (1379822302688047596636017450586957160722142562303423) (9505786432839105073557736650733317527005110641833125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082F02LogH4 = N3.frac (41418272087433061321301876) (366659214462357481155667275) := rfl
  have hInt19 : (3703628428912701829855225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (366659214462357481155667275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1357969490405586439079676664390473932429301520261875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75373263265926799210489 : Int) * (41418272087433061321301876 : Int) * (1357969490405586439079676664390473932429301520261875 : Int) = (3121830326065879650905826599497604041834434577364 : Int) * 3703628428912701829855225 * 366659214462357481155667275 := rfl
  have hBridge23 : ((q11EdgeS001G033082F02LogY ^ 2) * q11EdgeS001G033082F02LogH4) = N3.frac (3121830326065879650905826599497604041834434577364) (1357969490405586439079676664390473932429301520261875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1357969490405586439079676664390473932429301520261875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9505786432839105073557736650733317527005110641833125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1357969490405586439079676664390473932429301520261875 + (3121830326065879650905826599497604041834434577364 : Int) * 7) * (9505786432839105073557736650733317527005110641833125 : Int) = (1379822302688047596636017450586957160722142562303423 : Int) * 7 * 1357969490405586439079676664390473932429301520261875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G033082F02LogY ^ 2) * q11EdgeS001G033082F02LogH4)) = N3.frac (1379822302688047596636017450586957160722142562303423) (9505786432839105073557736650733317527005110641833125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9505786432839105073557736650733317527005110641833125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9505786432839105073557736650733317527005110641833125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1379822302688047596636017450586957160722142562303423 : Int) * 9505786432839105073557736650733317527005110641833125 = (1379822302688047596636017450586957160722142562303423 : Int) * 9505786432839105073557736650733317527005110641833125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G033082F02LogY ^ 2) * q11EdgeS001G033082F02LogH4)) = q11EdgeS001G033082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082F02LogY ^ 2) 3 2 q11EdgeS001G033082F02LogH4 q11EdgeS001G033082F02LogH3 q11EdgeS001G033082F02LogH4_exact hBridge32
theorem q11EdgeS001G033082F02LogH2_exact : hsum (q11EdgeS001G033082F02LogY ^ 2) 2 4 = q11EdgeS001G033082F02LogH2 := by
  have hBridge1 : q11EdgeS001G033082F02LogY = N3.frac (-274541915317) (1924481340235) := rfl
  have hInt2 : (1924481340235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1924481340235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3703628428912701829855225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-274541915317 : Int) * (-274541915317 : Int) * (3703628428912701829855225 : Int) = (75373263265926799210489 : Int) * 1924481340235 * 1924481340235 := rfl
  have hBridge6 : (q11EdgeS001G033082F02LogY * q11EdgeS001G033082F02LogY) = N3.frac (75373263265926799210489) (3703628428912701829855225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F02LogY ^ 2) = (q11EdgeS001G033082F02LogY * q11EdgeS001G033082F02LogY) := pow_two q11EdgeS001G033082F02LogY
  have hBridge8 : (q11EdgeS001G033082F02LogY ^ 2) = N3.frac (75373263265926799210489) (3703628428912701829855225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082F02LogH2 = N3.frac (7145181884047817741285380993054758216660858967256997841249279980719134069472) (35205900871835570971972687624377571254524833899637210639258902848947359328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082F02LogH3 = N3.frac (1379822302688047596636017450586957160722142562303423) (9505786432839105073557736650733317527005110641833125) := rfl
  have hInt19 : (3703628428912701829855225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9505786432839105073557736650733317527005110641833125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (35205900871835570971972687624377571254524833899637210639258902848947359328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75373263265926799210489 : Int) * (1379822302688047596636017450586957160722142562303423 : Int) * (35205900871835570971972687624377571254524833899637210639258902848947359328125 : Int) = (104001709680703546890843468179243965755892187329555713397499410929662203847 : Int) * 3703628428912701829855225 * 9505786432839105073557736650733317527005110641833125 := rfl
  have hBridge23 : ((q11EdgeS001G033082F02LogY ^ 2) * q11EdgeS001G033082F02LogH3) = N3.frac (104001709680703546890843468179243965755892187329555713397499410929662203847) (35205900871835570971972687624377571254524833899637210639258902848947359328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35205900871835570971972687624377571254524833899637210639258902848947359328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (35205900871835570971972687624377571254524833899637210639258902848947359328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 35205900871835570971972687624377571254524833899637210639258902848947359328125 + (104001709680703546890843468179243965755892187329555713397499410929662203847 : Int) * 5) * (35205900871835570971972687624377571254524833899637210639258902848947359328125 : Int) = (7145181884047817741285380993054758216660858967256997841249279980719134069472 : Int) * 5 * 35205900871835570971972687624377571254524833899637210639258902848947359328125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G033082F02LogY ^ 2) * q11EdgeS001G033082F02LogH3)) = N3.frac (7145181884047817741285380993054758216660858967256997841249279980719134069472) (35205900871835570971972687624377571254524833899637210639258902848947359328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35205900871835570971972687624377571254524833899637210639258902848947359328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35205900871835570971972687624377571254524833899637210639258902848947359328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7145181884047817741285380993054758216660858967256997841249279980719134069472 : Int) * 35205900871835570971972687624377571254524833899637210639258902848947359328125 = (7145181884047817741285380993054758216660858967256997841249279980719134069472 : Int) * 35205900871835570971972687624377571254524833899637210639258902848947359328125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G033082F02LogY ^ 2) * q11EdgeS001G033082F02LogH3)) = q11EdgeS001G033082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082F02LogY ^ 2) 2 3 q11EdgeS001G033082F02LogH3 q11EdgeS001G033082F02LogH2 q11EdgeS001G033082F02LogH3_exact hBridge32
theorem q11EdgeS001G033082F02LogH1_exact : hsum (q11EdgeS001G033082F02LogY ^ 2) 1 5 = q11EdgeS001G033082F02LogH1 := by
  have hBridge1 : q11EdgeS001G033082F02LogY = N3.frac (-274541915317) (1924481340235) := rfl
  have hInt2 : (1924481340235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1924481340235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3703628428912701829855225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-274541915317 : Int) * (-274541915317 : Int) * (3703628428912701829855225 : Int) = (75373263265926799210489 : Int) * 1924481340235 * 1924481340235 := rfl
  have hBridge6 : (q11EdgeS001G033082F02LogY * q11EdgeS001G033082F02LogY) = N3.frac (75373263265926799210489) (3703628428912701829855225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F02LogY ^ 2) = (q11EdgeS001G033082F02LogY * q11EdgeS001G033082F02LogY) := pow_two q11EdgeS001G033082F02LogY
  have hBridge8 : (q11EdgeS001G033082F02LogY ^ 2) = N3.frac (75373263265926799210489) (3703628428912701829855225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082F02LogH1 = N3.frac (44001747453366832133003451141345794959714439717806117453716878052039242021918877632141090398617326183) (130389575334412695340835623911702914621174214506815421012454411102178723186902490709990904022020703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082F02LogH2 = N3.frac (7145181884047817741285380993054758216660858967256997841249279980719134069472) (35205900871835570971972687624377571254524833899637210639258902848947359328125) := rfl
  have hInt19 : (3703628428912701829855225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (35205900871835570971972687624377571254524833899637210639258902848947359328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (130389575334412695340835623911702914621174214506815421012454411102178723186902490709990904022020703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75373263265926799210489 : Int) * (7145181884047817741285380993054758216660858967256997841249279980719134069472 : Int) * (130389575334412695340835623911702914621174214506815421012454411102178723186902490709990904022020703125 : Int) = (538555675229267019391576504111490085989701548867643782898741017979667626284714062144122391277091808 : Int) * 3703628428912701829855225 * 35205900871835570971972687624377571254524833899637210639258902848947359328125 := rfl
  have hBridge23 : ((q11EdgeS001G033082F02LogY ^ 2) * q11EdgeS001G033082F02LogH2) = N3.frac (538555675229267019391576504111490085989701548867643782898741017979667626284714062144122391277091808) (130389575334412695340835623911702914621174214506815421012454411102178723186902490709990904022020703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (130389575334412695340835623911702914621174214506815421012454411102178723186902490709990904022020703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (130389575334412695340835623911702914621174214506815421012454411102178723186902490709990904022020703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 130389575334412695340835623911702914621174214506815421012454411102178723186902490709990904022020703125 + (538555675229267019391576504111490085989701548867643782898741017979667626284714062144122391277091808 : Int) * 3) * (130389575334412695340835623911702914621174214506815421012454411102178723186902490709990904022020703125 : Int) = (44001747453366832133003451141345794959714439717806117453716878052039242021918877632141090398617326183 : Int) * 3 * 130389575334412695340835623911702914621174214506815421012454411102178723186902490709990904022020703125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G033082F02LogY ^ 2) * q11EdgeS001G033082F02LogH2)) = N3.frac (44001747453366832133003451141345794959714439717806117453716878052039242021918877632141090398617326183) (130389575334412695340835623911702914621174214506815421012454411102178723186902490709990904022020703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (130389575334412695340835623911702914621174214506815421012454411102178723186902490709990904022020703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (130389575334412695340835623911702914621174214506815421012454411102178723186902490709990904022020703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44001747453366832133003451141345794959714439717806117453716878052039242021918877632141090398617326183 : Int) * 130389575334412695340835623911702914621174214506815421012454411102178723186902490709990904022020703125 = (44001747453366832133003451141345794959714439717806117453716878052039242021918877632141090398617326183 : Int) * 130389575334412695340835623911702914621174214506815421012454411102178723186902490709990904022020703125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G033082F02LogY ^ 2) * q11EdgeS001G033082F02LogH2)) = q11EdgeS001G033082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082F02LogY ^ 2) 1 4 q11EdgeS001G033082F02LogH2 q11EdgeS001G033082F02LogH1 q11EdgeS001G033082F02LogH2_exact hBridge32
theorem q11EdgeS001G033082F02LogH0_exact : hsum (q11EdgeS001G033082F02LogY ^ 2) 0 6 = q11EdgeS001G033082F02LogH0 := by
  have hBridge1 : q11EdgeS001G033082F02LogY = N3.frac (-274541915317) (1924481340235) := rfl
  have hInt2 : (1924481340235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1924481340235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3703628428912701829855225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-274541915317 : Int) * (-274541915317 : Int) * (3703628428912701829855225 : Int) = (75373263265926799210489 : Int) * 1924481340235 * 1924481340235 := rfl
  have hBridge6 : (q11EdgeS001G033082F02LogY * q11EdgeS001G033082F02LogY) = N3.frac (75373263265926799210489) (3703628428912701829855225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F02LogY ^ 2) = (q11EdgeS001G033082F02LogY * q11EdgeS001G033082F02LogY) := pow_two q11EdgeS001G033082F02LogY
  have hBridge8 : (q11EdgeS001G033082F02LogY ^ 2) = N3.frac (75373263265926799210489) (3703628428912701829855225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082F02LogH0 = N3.frac (486231093337348711483965991602669014111128580830060042092775053732892856523813878455962677050619724272745891093984812043011612) (482914538042385269150186144238273026186871202727274265875417184337091323159207572129959626410558303390012160410286171455078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082F02LogH1 = N3.frac (44001747453366832133003451141345794959714439717806117453716878052039242021918877632141090398617326183) (130389575334412695340835623911702914621174214506815421012454411102178723186902490709990904022020703125) := rfl
  have hInt19 : (3703628428912701829855225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (130389575334412695340835623911702914621174214506815421012454411102178723186902490709990904022020703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (482914538042385269150186144238273026186871202727274265875417184337091323159207572129959626410558303390012160410286171455078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75373263265926799210489 : Int) * (44001747453366832133003451141345794959714439717806117453716878052039242021918877632141090398617326183 : Int) * (482914538042385269150186144238273026186871202727274265875417184337091323159207572129959626410558303390012160410286171455078125 : Int) = (3316555294963442333779847364395987924257378102785776217357869395801533364606306326003050640061420882733730683698640587933487 : Int) * 3703628428912701829855225 * 130389575334412695340835623911702914621174214506815421012454411102178723186902490709990904022020703125 := rfl
  have hBridge23 : ((q11EdgeS001G033082F02LogY ^ 2) * q11EdgeS001G033082F02LogH1) = N3.frac (3316555294963442333779847364395987924257378102785776217357869395801533364606306326003050640061420882733730683698640587933487) (482914538042385269150186144238273026186871202727274265875417184337091323159207572129959626410558303390012160410286171455078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (482914538042385269150186144238273026186871202727274265875417184337091323159207572129959626410558303390012160410286171455078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (482914538042385269150186144238273026186871202727274265875417184337091323159207572129959626410558303390012160410286171455078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 482914538042385269150186144238273026186871202727274265875417184337091323159207572129959626410558303390012160410286171455078125 + (3316555294963442333779847364395987924257378102785776217357869395801533364606306326003050640061420882733730683698640587933487 : Int) * 1) * (482914538042385269150186144238273026186871202727274265875417184337091323159207572129959626410558303390012160410286171455078125 : Int) = (486231093337348711483965991602669014111128580830060042092775053732892856523813878455962677050619724272745891093984812043011612 : Int) * 1 * 482914538042385269150186144238273026186871202727274265875417184337091323159207572129959626410558303390012160410286171455078125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G033082F02LogY ^ 2) * q11EdgeS001G033082F02LogH1)) = N3.frac (486231093337348711483965991602669014111128580830060042092775053732892856523813878455962677050619724272745891093984812043011612) (482914538042385269150186144238273026186871202727274265875417184337091323159207572129959626410558303390012160410286171455078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (482914538042385269150186144238273026186871202727274265875417184337091323159207572129959626410558303390012160410286171455078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (482914538042385269150186144238273026186871202727274265875417184337091323159207572129959626410558303390012160410286171455078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (486231093337348711483965991602669014111128580830060042092775053732892856523813878455962677050619724272745891093984812043011612 : Int) * 482914538042385269150186144238273026186871202727274265875417184337091323159207572129959626410558303390012160410286171455078125 = (486231093337348711483965991602669014111128580830060042092775053732892856523813878455962677050619724272745891093984812043011612 : Int) * 482914538042385269150186144238273026186871202727274265875417184337091323159207572129959626410558303390012160410286171455078125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G033082F02LogY ^ 2) * q11EdgeS001G033082F02LogH1)) = q11EdgeS001G033082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082F02LogY ^ 2) 0 5 q11EdgeS001G033082F02LogH1 q11EdgeS001G033082F02LogH0 q11EdgeS001G033082F02LogH1_exact hBridge32
theorem q11EdgeS001G033082F02LogP0_exact : (q11EdgeS001G033082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G033082F02LogP0 := by
  have hBridge1 : q11EdgeS001G033082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G033082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G033082F02LogP1_exact : (q11EdgeS001G033082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G033082F02LogP1 := by
  have hBridge1 : q11EdgeS001G033082F02LogP1 = N3.frac (75373263265926799210489) (3703628428912701829855225) := rfl
  have hBridge2 : q11EdgeS001G033082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G033082F02LogY = N3.frac (-274541915317) (1924481340235) := rfl
  have hInt4 : (1924481340235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1924481340235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3703628428912701829855225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-274541915317 : Int) * (-274541915317 : Int) * (3703628428912701829855225 : Int) = (75373263265926799210489 : Int) * 1924481340235 * 1924481340235 := rfl
  have hBridge8 : (q11EdgeS001G033082F02LogY * q11EdgeS001G033082F02LogY) = N3.frac (75373263265926799210489) (3703628428912701829855225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082F02LogY ^ 2) = (q11EdgeS001G033082F02LogY * q11EdgeS001G033082F02LogY) := pow_two q11EdgeS001G033082F02LogY
  have hBridge10 : (q11EdgeS001G033082F02LogY ^ 2) = N3.frac (75373263265926799210489) (3703628428912701829855225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3703628428912701829855225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3703628428912701829855225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (75373263265926799210489 : Int) * (3703628428912701829855225 : Int) = (75373263265926799210489 : Int) * 1 * 3703628428912701829855225 := rfl
  have hBridge15 : (q11EdgeS001G033082F02LogP0 * (q11EdgeS001G033082F02LogY ^ 2)) = N3.frac (75373263265926799210489) (3703628428912701829855225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3703628428912701829855225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3703628428912701829855225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (75373263265926799210489 : Int) * 3703628428912701829855225 = (75373263265926799210489 : Int) * 3703628428912701829855225 := rfl
  have hBridge19 : (q11EdgeS001G033082F02LogP0 * (q11EdgeS001G033082F02LogY ^ 2)) = q11EdgeS001G033082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082F02LogY ^ 2) 0 q11EdgeS001G033082F02LogP0 q11EdgeS001G033082F02LogP1 q11EdgeS001G033082F02LogP0_exact hBridge19
theorem q11EdgeS001G033082F02LogP2_exact : (q11EdgeS001G033082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G033082F02LogP2 := by
  have hBridge1 : q11EdgeS001G033082F02LogP2 = N3.frac (5681128815354710221997822049549733033727619121) (13716863539450368071511885498893676085144459800625) := rfl
  have hBridge2 : q11EdgeS001G033082F02LogP1 = N3.frac (75373263265926799210489) (3703628428912701829855225) := rfl
  have hBridge3 : q11EdgeS001G033082F02LogY = N3.frac (-274541915317) (1924481340235) := rfl
  have hInt4 : (1924481340235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1924481340235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3703628428912701829855225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-274541915317 : Int) * (-274541915317 : Int) * (3703628428912701829855225 : Int) = (75373263265926799210489 : Int) * 1924481340235 * 1924481340235 := rfl
  have hBridge8 : (q11EdgeS001G033082F02LogY * q11EdgeS001G033082F02LogY) = N3.frac (75373263265926799210489) (3703628428912701829855225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082F02LogY ^ 2) = (q11EdgeS001G033082F02LogY * q11EdgeS001G033082F02LogY) := pow_two q11EdgeS001G033082F02LogY
  have hBridge10 : (q11EdgeS001G033082F02LogY ^ 2) = N3.frac (75373263265926799210489) (3703628428912701829855225) := hBridge9.trans hBridge8
  have hInt11 : (3703628428912701829855225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3703628428912701829855225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13716863539450368071511885498893676085144459800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75373263265926799210489 : Int) * (75373263265926799210489 : Int) * (13716863539450368071511885498893676085144459800625 : Int) = (5681128815354710221997822049549733033727619121 : Int) * 3703628428912701829855225 * 3703628428912701829855225 := rfl
  have hBridge15 : (q11EdgeS001G033082F02LogP1 * (q11EdgeS001G033082F02LogY ^ 2)) = N3.frac (5681128815354710221997822049549733033727619121) (13716863539450368071511885498893676085144459800625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13716863539450368071511885498893676085144459800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13716863539450368071511885498893676085144459800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5681128815354710221997822049549733033727619121 : Int) * 13716863539450368071511885498893676085144459800625 = (5681128815354710221997822049549733033727619121 : Int) * 13716863539450368071511885498893676085144459800625 := rfl
  have hBridge19 : (q11EdgeS001G033082F02LogP1 * (q11EdgeS001G033082F02LogY ^ 2)) = q11EdgeS001G033082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082F02LogY ^ 2) 1 q11EdgeS001G033082F02LogP1 q11EdgeS001G033082F02LogP2 q11EdgeS001G033082F02LogP1_exact hBridge19
theorem q11EdgeS001G033082F02LogP3_exact : (q11EdgeS001G033082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G033082F02LogP3 := by
  have hBridge1 : q11EdgeS001G033082F02LogP3 = N3.frac (428205217847373413621185488891568862057419168722380370275016500160169) (50802165760224489137045725287702123022402357719534214486665083476114515625) := rfl
  have hBridge2 : q11EdgeS001G033082F02LogP2 = N3.frac (5681128815354710221997822049549733033727619121) (13716863539450368071511885498893676085144459800625) := rfl
  have hBridge3 : q11EdgeS001G033082F02LogY = N3.frac (-274541915317) (1924481340235) := rfl
  have hInt4 : (1924481340235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1924481340235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3703628428912701829855225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-274541915317 : Int) * (-274541915317 : Int) * (3703628428912701829855225 : Int) = (75373263265926799210489 : Int) * 1924481340235 * 1924481340235 := rfl
  have hBridge8 : (q11EdgeS001G033082F02LogY * q11EdgeS001G033082F02LogY) = N3.frac (75373263265926799210489) (3703628428912701829855225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082F02LogY ^ 2) = (q11EdgeS001G033082F02LogY * q11EdgeS001G033082F02LogY) := pow_two q11EdgeS001G033082F02LogY
  have hBridge10 : (q11EdgeS001G033082F02LogY ^ 2) = N3.frac (75373263265926799210489) (3703628428912701829855225) := hBridge9.trans hBridge8
  have hInt11 : (13716863539450368071511885498893676085144459800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3703628428912701829855225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50802165760224489137045725287702123022402357719534214486665083476114515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5681128815354710221997822049549733033727619121 : Int) * (75373263265926799210489 : Int) * (50802165760224489137045725287702123022402357719534214486665083476114515625 : Int) = (428205217847373413621185488891568862057419168722380370275016500160169 : Int) * 13716863539450368071511885498893676085144459800625 * 3703628428912701829855225 := rfl
  have hBridge15 : (q11EdgeS001G033082F02LogP2 * (q11EdgeS001G033082F02LogY ^ 2)) = N3.frac (428205217847373413621185488891568862057419168722380370275016500160169) (50802165760224489137045725287702123022402357719534214486665083476114515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50802165760224489137045725287702123022402357719534214486665083476114515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50802165760224489137045725287702123022402357719534214486665083476114515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (428205217847373413621185488891568862057419168722380370275016500160169 : Int) * 50802165760224489137045725287702123022402357719534214486665083476114515625 = (428205217847373413621185488891568862057419168722380370275016500160169 : Int) * 50802165760224489137045725287702123022402357719534214486665083476114515625 := rfl
  have hBridge19 : (q11EdgeS001G033082F02LogP2 * (q11EdgeS001G033082F02LogY ^ 2)) = q11EdgeS001G033082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082F02LogY ^ 2) 2 q11EdgeS001G033082F02LogP2 q11EdgeS001G033082F02LogP3 q11EdgeS001G033082F02LogP2_exact hBridge19
theorem q11EdgeS001G033082F02LogP4_exact : (q11EdgeS001G033082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G033082F02LogP4 := by
  have hBridge1 : q11EdgeS001G033082F02LogP4 = N3.frac (32275224616653613151459566767468436428359254051652821579963835928786969480041677571244812641) (188152345359902879279705085009672315470669862203196855717827433047876945435645729740246614750390625) := rfl
  have hBridge2 : q11EdgeS001G033082F02LogP3 = N3.frac (428205217847373413621185488891568862057419168722380370275016500160169) (50802165760224489137045725287702123022402357719534214486665083476114515625) := rfl
  have hBridge3 : q11EdgeS001G033082F02LogY = N3.frac (-274541915317) (1924481340235) := rfl
  have hInt4 : (1924481340235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1924481340235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3703628428912701829855225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-274541915317 : Int) * (-274541915317 : Int) * (3703628428912701829855225 : Int) = (75373263265926799210489 : Int) * 1924481340235 * 1924481340235 := rfl
  have hBridge8 : (q11EdgeS001G033082F02LogY * q11EdgeS001G033082F02LogY) = N3.frac (75373263265926799210489) (3703628428912701829855225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082F02LogY ^ 2) = (q11EdgeS001G033082F02LogY * q11EdgeS001G033082F02LogY) := pow_two q11EdgeS001G033082F02LogY
  have hBridge10 : (q11EdgeS001G033082F02LogY ^ 2) = N3.frac (75373263265926799210489) (3703628428912701829855225) := hBridge9.trans hBridge8
  have hInt11 : (50802165760224489137045725287702123022402357719534214486665083476114515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3703628428912701829855225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (188152345359902879279705085009672315470669862203196855717827433047876945435645729740246614750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (428205217847373413621185488891568862057419168722380370275016500160169 : Int) * (75373263265926799210489 : Int) * (188152345359902879279705085009672315470669862203196855717827433047876945435645729740246614750390625 : Int) = (32275224616653613151459566767468436428359254051652821579963835928786969480041677571244812641 : Int) * 50802165760224489137045725287702123022402357719534214486665083476114515625 * 3703628428912701829855225 := rfl
  have hBridge15 : (q11EdgeS001G033082F02LogP3 * (q11EdgeS001G033082F02LogY ^ 2)) = N3.frac (32275224616653613151459566767468436428359254051652821579963835928786969480041677571244812641) (188152345359902879279705085009672315470669862203196855717827433047876945435645729740246614750390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (188152345359902879279705085009672315470669862203196855717827433047876945435645729740246614750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (188152345359902879279705085009672315470669862203196855717827433047876945435645729740246614750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32275224616653613151459566767468436428359254051652821579963835928786969480041677571244812641 : Int) * 188152345359902879279705085009672315470669862203196855717827433047876945435645729740246614750390625 = (32275224616653613151459566767468436428359254051652821579963835928786969480041677571244812641 : Int) * 188152345359902879279705085009672315470669862203196855717827433047876945435645729740246614750390625 := rfl
  have hBridge19 : (q11EdgeS001G033082F02LogP3 * (q11EdgeS001G033082F02LogY ^ 2)) = q11EdgeS001G033082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082F02LogY ^ 2) 3 q11EdgeS001G033082F02LogP3 q11EdgeS001G033082F02LogP4 q11EdgeS001G033082F02LogP3_exact hBridge19
theorem q11EdgeS001G033082F02LogP5_exact : (q11EdgeS001G033082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G033082F02LogP5 := by
  have hBridge1 : q11EdgeS001G033082F02LogP5 = N3.frac (2432689001997954140071497951317205450150734096365276672991416264105565707440673222091254622571537724269615526991449) (696846375241537184920903527039355016142671288206744972403199400197822977141713668297200038110473742265529813001855947265625) := rfl
  have hBridge2 : q11EdgeS001G033082F02LogP4 = N3.frac (32275224616653613151459566767468436428359254051652821579963835928786969480041677571244812641) (188152345359902879279705085009672315470669862203196855717827433047876945435645729740246614750390625) := rfl
  have hBridge3 : q11EdgeS001G033082F02LogY = N3.frac (-274541915317) (1924481340235) := rfl
  have hInt4 : (1924481340235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1924481340235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3703628428912701829855225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-274541915317 : Int) * (-274541915317 : Int) * (3703628428912701829855225 : Int) = (75373263265926799210489 : Int) * 1924481340235 * 1924481340235 := rfl
  have hBridge8 : (q11EdgeS001G033082F02LogY * q11EdgeS001G033082F02LogY) = N3.frac (75373263265926799210489) (3703628428912701829855225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082F02LogY ^ 2) = (q11EdgeS001G033082F02LogY * q11EdgeS001G033082F02LogY) := pow_two q11EdgeS001G033082F02LogY
  have hBridge10 : (q11EdgeS001G033082F02LogY ^ 2) = N3.frac (75373263265926799210489) (3703628428912701829855225) := hBridge9.trans hBridge8
  have hInt11 : (188152345359902879279705085009672315470669862203196855717827433047876945435645729740246614750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3703628428912701829855225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (696846375241537184920903527039355016142671288206744972403199400197822977141713668297200038110473742265529813001855947265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32275224616653613151459566767468436428359254051652821579963835928786969480041677571244812641 : Int) * (75373263265926799210489 : Int) * (696846375241537184920903527039355016142671288206744972403199400197822977141713668297200038110473742265529813001855947265625 : Int) = (2432689001997954140071497951317205450150734096365276672991416264105565707440673222091254622571537724269615526991449 : Int) * 188152345359902879279705085009672315470669862203196855717827433047876945435645729740246614750390625 * 3703628428912701829855225 := rfl
  have hBridge15 : (q11EdgeS001G033082F02LogP4 * (q11EdgeS001G033082F02LogY ^ 2)) = N3.frac (2432689001997954140071497951317205450150734096365276672991416264105565707440673222091254622571537724269615526991449) (696846375241537184920903527039355016142671288206744972403199400197822977141713668297200038110473742265529813001855947265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (696846375241537184920903527039355016142671288206744972403199400197822977141713668297200038110473742265529813001855947265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (696846375241537184920903527039355016142671288206744972403199400197822977141713668297200038110473742265529813001855947265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2432689001997954140071497951317205450150734096365276672991416264105565707440673222091254622571537724269615526991449 : Int) * 696846375241537184920903527039355016142671288206744972403199400197822977141713668297200038110473742265529813001855947265625 = (2432689001997954140071497951317205450150734096365276672991416264105565707440673222091254622571537724269615526991449 : Int) * 696846375241537184920903527039355016142671288206744972403199400197822977141713668297200038110473742265529813001855947265625 := rfl
  have hBridge19 : (q11EdgeS001G033082F02LogP4 * (q11EdgeS001G033082F02LogY ^ 2)) = q11EdgeS001G033082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082F02LogY ^ 2) 4 q11EdgeS001G033082F02LogP4 q11EdgeS001G033082F02LogP5 q11EdgeS001G033082F02LogP4_exact hBridge19
theorem q11EdgeS001G033082F02LogP6_exact : (q11EdgeS001G033082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G033082F02LogP6 := by
  have hBridge1 : q11EdgeS001G033082F02LogP6 = N3.frac (183359708591716522637422678248151373137596481947153386484500444424714067042128824344926677216273542724963483798033958325408235602654108561) (2580860045929325446303082980903185421005746283987854824511263095630774088889427126631322826823809818733933331130451273263697254975875738828369140625) := rfl
  have hBridge2 : q11EdgeS001G033082F02LogP5 = N3.frac (2432689001997954140071497951317205450150734096365276672991416264105565707440673222091254622571537724269615526991449) (696846375241537184920903527039355016142671288206744972403199400197822977141713668297200038110473742265529813001855947265625) := rfl
  have hBridge3 : q11EdgeS001G033082F02LogY = N3.frac (-274541915317) (1924481340235) := rfl
  have hInt4 : (1924481340235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1924481340235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3703628428912701829855225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-274541915317 : Int) * (-274541915317 : Int) * (3703628428912701829855225 : Int) = (75373263265926799210489 : Int) * 1924481340235 * 1924481340235 := rfl
  have hBridge8 : (q11EdgeS001G033082F02LogY * q11EdgeS001G033082F02LogY) = N3.frac (75373263265926799210489) (3703628428912701829855225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082F02LogY ^ 2) = (q11EdgeS001G033082F02LogY * q11EdgeS001G033082F02LogY) := pow_two q11EdgeS001G033082F02LogY
  have hBridge10 : (q11EdgeS001G033082F02LogY ^ 2) = N3.frac (75373263265926799210489) (3703628428912701829855225) := hBridge9.trans hBridge8
  have hInt11 : (696846375241537184920903527039355016142671288206744972403199400197822977141713668297200038110473742265529813001855947265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3703628428912701829855225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2580860045929325446303082980903185421005746283987854824511263095630774088889427126631322826823809818733933331130451273263697254975875738828369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2432689001997954140071497951317205450150734096365276672991416264105565707440673222091254622571537724269615526991449 : Int) * (75373263265926799210489 : Int) * (2580860045929325446303082980903185421005746283987854824511263095630774088889427126631322826823809818733933331130451273263697254975875738828369140625 : Int) = (183359708591716522637422678248151373137596481947153386484500444424714067042128824344926677216273542724963483798033958325408235602654108561 : Int) * 696846375241537184920903527039355016142671288206744972403199400197822977141713668297200038110473742265529813001855947265625 * 3703628428912701829855225 := rfl
  have hBridge15 : (q11EdgeS001G033082F02LogP5 * (q11EdgeS001G033082F02LogY ^ 2)) = N3.frac (183359708591716522637422678248151373137596481947153386484500444424714067042128824344926677216273542724963483798033958325408235602654108561) (2580860045929325446303082980903185421005746283987854824511263095630774088889427126631322826823809818733933331130451273263697254975875738828369140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2580860045929325446303082980903185421005746283987854824511263095630774088889427126631322826823809818733933331130451273263697254975875738828369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2580860045929325446303082980903185421005746283987854824511263095630774088889427126631322826823809818733933331130451273263697254975875738828369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (183359708591716522637422678248151373137596481947153386484500444424714067042128824344926677216273542724963483798033958325408235602654108561 : Int) * 2580860045929325446303082980903185421005746283987854824511263095630774088889427126631322826823809818733933331130451273263697254975875738828369140625 = (183359708591716522637422678248151373137596481947153386484500444424714067042128824344926677216273542724963483798033958325408235602654108561 : Int) * 2580860045929325446303082980903185421005746283987854824511263095630774088889427126631322826823809818733933331130451273263697254975875738828369140625 := rfl
  have hBridge19 : (q11EdgeS001G033082F02LogP5 * (q11EdgeS001G033082F02LogY ^ 2)) = q11EdgeS001G033082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082F02LogY ^ 2) 5 q11EdgeS001G033082F02LogP5 q11EdgeS001G033082F02LogP6 q11EdgeS001G033082F02LogP5_exact hBridge19
def q11EdgeS001G033082F02LogPositive : QI := ⟨((873688759435 : Rat) / 274877906944), ((873688759447 : Rat) / 274877906944)⟩
theorem q11EdgeS001G033082F02LogPositive_exact : logPos q11EdgeS001G033082F02LogArgument q11EdgeS001G033082F02LogK = q11EdgeS001G033082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G033082F02LogArgument q11EdgeS001G033082F02LogK q11EdgeS001G033082F02LogDown q11EdgeS001G033082F02LogUp q11EdgeS001G033082F02LogY q11EdgeS001G033082F02LogH0 q11EdgeS001G033082F02LogP6 q11EdgeS001G033082F02LogPositive
    q11EdgeS001G033082F02LogDown_exact q11EdgeS001G033082F02LogUp_exact q11EdgeS001G033082F02LogY_exact q11EdgeS001G033082F02LogH0_exact q11EdgeS001G033082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082F02LogDown = N3.frac (824969712459) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G033082F02LogUp = N3.frac (206242428115) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G033082F02LogY = N3.frac (-274541915317) (1924481340235) := rfl
  have hBridge7 : q11EdgeS001G033082F02LogH0 = N3.frac (486231093337348711483965991602669014111128580830060042092775053732892856523813878455962677050619724272745891093984812043011612) (482914538042385269150186144238273026186871202727274265875417184337091323159207572129959626410558303390012160410286171455078125) := rfl
  have hBridge8 : q11EdgeS001G033082F02LogP6 = N3.frac (183359708591716522637422678248151373137596481947153386484500444424714067042128824344926677216273542724963483798033958325408235602654108561) (2580860045929325446303082980903185421005746283987854824511263095630774088889427126631322826823809818733933331130451273263697254975875738828369140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (824969712459 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 824969712458 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G033082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1924481340235 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1924481340234 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-274541915317 : Int) * 1 < (0 : Int) * 1924481340235 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274541915316 rfl
  have hBridge16 : q11EdgeS001G033082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G033082F02LogY) = N3.frac (274541915317) (1924481340235) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-274541915317) (1924481340235))
  have hInt18 : (1924481340235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (482914538042385269150186144238273026186871202727274265875417184337091323159207572129959626410558303390012160410286171455078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (929360017390775496010371430363398696617959143785911166380348588452795559615021282693225135431031146062618346379335338721755750096630859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-274541915317 : Int) * (486231093337348711483965991602669014111128580830060042092775053732892856523813878455962677050619724272745891093984812043011612 : Int) * (929360017390775496010371430363398696617959143785911166380348588452795559615021282693225135431031146062618346379335338721755750096630859375 : Int) = (-133490815651514712861530056669887889583277340865544733644260104259465995353195140812926235996543859663658091843784482755996655743351661004 : Int) * 1924481340235 * 482914538042385269150186144238273026186871202727274265875417184337091323159207572129959626410558303390012160410286171455078125 := rfl
  have hBridge22 : (q11EdgeS001G033082F02LogY * q11EdgeS001G033082F02LogH0) = N3.frac (-133490815651514712861530056669887889583277340865544733644260104259465995353195140812926235996543859663658091843784482755996655743351661004) (929360017390775496010371430363398696617959143785911166380348588452795559615021282693225135431031146062618346379335338721755750096630859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (929360017390775496010371430363398696617959143785911166380348588452795559615021282693225135431031146062618346379335338721755750096630859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (929360017390775496010371430363398696617959143785911166380348588452795559615021282693225135431031146062618346379335338721755750096630859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-133490815651514712861530056669887889583277340865544733644260104259465995353195140812926235996543859663658091843784482755996655743351661004 : Int) * (929360017390775496010371430363398696617959143785911166380348588452795559615021282693225135431031146062618346379335338721755750096630859375 : Int) = (-266981631303029425723060113339775779166554681731089467288520208518931990706390281625852471993087719327316183687568965511993311486703322008 : Int) * 1 * 929360017390775496010371430363398696617959143785911166380348588452795559615021282693225135431031146062618346379335338721755750096630859375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G033082F02LogY * q11EdgeS001G033082F02LogH0)) = N3.frac (-266981631303029425723060113339775779166554681731089467288520208518931990706390281625852471993087719327316183687568965511993311486703322008) (929360017390775496010371430363398696617959143785911166380348588452795559615021282693225135431031146062618346379335338721755750096630859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1924481340235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2580860045929325446303082980903185421005746283987854824511263095630774088889427126631322826823809818733933331130451273263697254975875738828369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4966817000149031890990846661100981189797851330245317773138046331132207091296435739380813214496834328165832427967068913990882315827263864453240672389315185546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (274541915317 : Int) * (183359708591716522637422678248151373137596481947153386484500444424714067042128824344926677216273542724963483798033958325408235602654108561 : Int) * (4966817000149031890990846661100981189797851330245317773138046331132207091296435739380813214496834328165832427967068913990882315827263864453240672389315185546875 : Int) = (50339925588736834885593010426739312195739281935652504301437493346298714175818792364709627814884364261104506190797140517664534948278248732996186728837 : Int) * 1924481340235 * 2580860045929325446303082980903185421005746283987854824511263095630774088889427126631322826823809818733933331130451273263697254975875738828369140625 := rfl
  have hBridge32 : ((-q11EdgeS001G033082F02LogY) * q11EdgeS001G033082F02LogP6) = N3.frac (50339925588736834885593010426739312195739281935652504301437493346298714175818792364709627814884364261104506190797140517664534948278248732996186728837) (4966817000149031890990846661100981189797851330245317773138046331132207091296435739380813214496834328165832427967068913990882315827263864453240672389315185546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1924481340235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1924481340235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3703628428912701829855225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-274541915317 : Int) * (-274541915317 : Int) * (3703628428912701829855225 : Int) = (75373263265926799210489 : Int) * 1924481340235 * 1924481340235 := rfl
  have hBridge37 : (q11EdgeS001G033082F02LogY * q11EdgeS001G033082F02LogY) = N3.frac (75373263265926799210489) (3703628428912701829855225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G033082F02LogY ^ 2) = (q11EdgeS001G033082F02LogY * q11EdgeS001G033082F02LogY) := pow_two q11EdgeS001G033082F02LogY
  have hBridge39 : (q11EdgeS001G033082F02LogY ^ 2) = N3.frac (75373263265926799210489) (3703628428912701829855225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3703628428912701829855225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3703628428912701829855225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3703628428912701829855225 - (75373263265926799210489 : Int) * 1) * (3703628428912701829855225 : Int) = (3628255165646775030644736 : Int) * 1 * 3703628428912701829855225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G033082F02LogY ^ 2)) = N3.frac (3628255165646775030644736) (3703628428912701829855225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4966817000149031890990846661100981189797851330245317773138046331132207091296435739380813214496834328165832427967068913990882315827263864453240672389315185546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3703628428912701829855225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4865736340322738629845567444606451717660247088937990605301959069690119797022628152518315995128373429236973826864975688066534062640116955978734868889600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3628255165646775030644736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (50339925588736834885593010426739312195739281935652504301437493346298714175818792364709627814884364261104506190797140517664534948278248732996186728837 : Int) * 3703628428912701829855225 * (4865736340322738629845567444606451717660247088937990605301959069690119797022628152518315995128373429236973826864975688066534062640116955978734868889600000000000 : Int) = (50339925588736834885593010426739312195739281935652504301437493346298714175818792364709627814884364261104506190797140517664534948278248732996186728837 : Int) * 4966817000149031890990846661100981189797851330245317773138046331132207091296435739380813214496834328165832427967068913990882315827263864453240672389315185546875 * (3628255165646775030644736 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G033082F02LogY) * q11EdgeS001G033082F02LogP6) / ((1 : Rat) - (q11EdgeS001G033082F02LogY ^ 2))) = N3.frac (50339925588736834885593010426739312195739281935652504301437493346298714175818792364709627814884364261104506190797140517664534948278248732996186728837) (4865736340322738629845567444606451717660247088937990605301959069690119797022628152518315995128373429236973826864975688066534062640116955978734868889600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4865736340322738629845567444606451717660247088937990605301959069690119797022628152518315995128373429236973826864975688066534062640116955978734868889600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2432868170161369314922783722303225858830123544468995302650979534845059898511314076259157997564186714618486913432487844033267031320058477989367434444800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (50339925588736834885593010426739312195739281935652504301437493346298714175818792364709627814884364261104506190797140517664534948278248732996186728837 : Int) * (2432868170161369314922783722303225858830123544468995302650979534845059898511314076259157997564186714618486913432487844033267031320058477989367434444800000000000 : Int) = (50339925588736834885593010426739312195739281935652504301437493346298714175818792364709627814884364261104506190797140517664534948278248732996186728837 : Int) * 1 * 4865736340322738629845567444606451717660247088937990605301959069690119797022628152518315995128373429236973826864975688066534062640116955978734868889600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G033082F02LogY) * q11EdgeS001G033082F02LogP6) / ((1 : Rat) - (q11EdgeS001G033082F02LogY ^ 2)))) = N3.frac (50339925588736834885593010426739312195739281935652504301437493346298714175818792364709627814884364261104506190797140517664534948278248732996186728837) (2432868170161369314922783722303225858830123544468995302650979534845059898511314076259157997564186714618486913432487844033267031320058477989367434444800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS001G033082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G033082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G033082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G033082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((206242428115 : Int) * 1099511627776 - (824969712459 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G033082F02LogUp - q11EdgeS001G033082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (824969712459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (824969712459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (824969712459 : Int) = (1 : Int) * 1099511627776 * (824969712459 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G033082F02LogUp - q11EdgeS001G033082F02LogDown) / q11EdgeS001G033082F02LogDown) = N3.frac (1) (824969712459) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (929360017390775496010371430363398696617959143785911166380348588452795559615021282693225135431031146062618346379335338721755750096630859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2432868170161369314922783722303225858830123544468995302650979534845059898511314076259157997564186714618486913432487844033267031320058477989367434444800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (112398509461455262349432607970409034677951707754467582982475254509841767311222710323173099487465426215374095400580938394336936846986701683108775471349760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-266981631303029425723060113339775779166554681731089467288520208518931990706390281625852471993087719327316183687568965511993311486703322008 : Int) * 2432868170161369314922783722303225858830123544468995302650979534845059898511314076259157997564186714618486913432487844033267031320058477989367434444800000000000 - (50339925588736834885593010426739312195739281935652504301437493346298714175818792364709627814884364261104506190797140517664534948278248732996186728837 : Int) * 929360017390775496010371430363398696617959143785911166380348588452795559615021282693225135431031146062618346379335338721755750096630859375) * (112398509461455262349432607970409034677951707754467582982475254509841767311222710323173099487465426215374095400580938394336936846986701683108775471349760000000000 : Int) = (-32289249432593012788675481131155457982484395698233553385316000138209224554811080489307870226825677735402136225396453310842363130221503542715007647714924268810599 : Int) * 929360017390775496010371430363398696617959143785911166380348588452795559615021282693225135431031146062618346379335338721755750096630859375 * 2432868170161369314922783722303225858830123544468995302650979534845059898511314076259157997564186714618486913432487844033267031320058477989367434444800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G033082F02LogY * q11EdgeS001G033082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G033082F02LogY) * q11EdgeS001G033082F02LogP6) / ((1 : Rat) - (q11EdgeS001G033082F02LogY ^ 2))))) = N3.frac (-32289249432593012788675481131155457982484395698233553385316000138209224554811080489307870226825677735402136225396453310842363130221503542715007647714924268810599) (112398509461455262349432607970409034677951707754467582982475254509841767311222710323173099487465426215374095400580938394336936846986701683108775471349760000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G033082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (112398509461455262349432607970409034677951707754467582982475254509841767311222710323173099487465426215374095400580938394336936846986701683108775471349760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1097641693959524046381177812211025729276872146039722490063234907322673508898659280499737299682279552884512650396298226507196648896354508624109135462400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-32289249432593012788675481131155457982484395698233553385316000138209224554811080489307870226825677735402136225396453310842363130221503542715007647714924268810599 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 112398509461455262349432607970409034677951707754467582982475254509841767311222710323173099487465426215374095400580938394336936846986701683108775471349760000000000) * (1097641693959524046381177812211025729276872146039722490063234907322673508898659280499737299682279552884512650396298226507196648896354508624109135462400000000000000000000 : Int) = (3488811525675266083707932592766572572335327273893778262451876028948021895609724657392356698473510314422067960065517005815657872561124722848782074204535646859746170987729 : Int) * 112398509461455262349432607970409034677951707754467582982475254509841767311222710323173099487465426215374095400580938394336936846986701683108775471349760000000000 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G033082F02LogY * q11EdgeS001G033082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G033082F02LogY) * q11EdgeS001G033082F02LogP6) / ((1 : Rat) - (q11EdgeS001G033082F02LogY ^ 2))))) + ((q11EdgeS001G033082F02LogK : Rat) * L2.lo)) = N3.frac (3488811525675266083707932592766572572335327273893778262451876028948021895609724657392356698473510314422067960065517005815657872561124722848782074204535646859746170987729) (1097641693959524046381177812211025729276872146039722490063234907322673508898659280499737299682279552884512650396298226507196648896354508624109135462400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (929360017390775496010371430363398696617959143785911166380348588452795559615021282693225135431031146062618346379335338721755750096630859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2432868170161369314922783722303225858830123544468995302650979534845059898511314076259157997564186714618486913432487844033267031320058477989367434444800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (561992547307276311747163039852045173389758538772337914912376272549208836556113551615865497437327131076870477002904691971684684234933508415543877356748800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-266981631303029425723060113339775779166554681731089467288520208518931990706390281625852471993087719327316183687568965511993311486703322008 : Int) * 2432868170161369314922783722303225858830123544468995302650979534845059898511314076259157997564186714618486913432487844033267031320058477989367434444800000000000 + (50339925588736834885593010426739312195739281935652504301437493346298714175818792364709627814884364261104506190797140517664534948278248732996186728837 : Int) * 929360017390775496010371430363398696617959143785911166380348588452795559615021282693225135431031146062618346379335338721755750096630859375) * (561992547307276311747163039852045173389758538772337914912376272549208836556113551615865497437327131076870477002904691971684684234933508415543877356748800000000000 : Int) = (-161446247139708018321380987938633319095268416256736218672308543703782000848065396497311069061632540626534104838351984694063536731946502567470487323930383075330301 : Int) * 929360017390775496010371430363398696617959143785911166380348588452795559615021282693225135431031146062618346379335338721755750096630859375 * 2432868170161369314922783722303225858830123544468995302650979534845059898511314076259157997564186714618486913432487844033267031320058477989367434444800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G033082F02LogY * q11EdgeS001G033082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G033082F02LogY) * q11EdgeS001G033082F02LogP6) / ((1 : Rat) - (q11EdgeS001G033082F02LogY ^ 2))))) = N3.frac (-161446247139708018321380987938633319095268416256736218672308543703782000848065396497311069061632540626534104838351984694063536731946502567470487323930383075330301) (561992547307276311747163039852045173389758538772337914912376272549208836556113551615865497437327131076870477002904691971684684234933508415543877356748800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (561992547307276311747163039852045173389758538772337914912376272549208836556113551615865497437327131076870477002904691971684684234933508415543877356748800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (824969712459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (561992547307276311747163039852045173389758538772337914912376272549208836556113551615865497437327131076870477002904691971684684234933508415543877356748800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-161446247139708018321380987938633319095268416256736218672308543703782000848065396497311069061632540626534104838351984694063536731946502567470487323930383075330301 : Int) * 824969712459 + (1 : Int) * 561992547307276311747163039852045173389758538772337914912376272549208836556113551615865497437327131076870477002904691971684684234933508415543877356748800000000000) * (561992547307276311747163039852045173389758538772337914912376272549208836556113551615865497437327131076870477002904691971684684234933508415543877356748800000000000 : Int) = (-161446247139026790224373479116029760905150265635316159309522470089247206286446705055251031129342599675930764100492341819895413802448557242181531013607183075330301 : Int) * 561992547307276311747163039852045173389758538772337914912376272549208836556113551615865497437327131076870477002904691971684684234933508415543877356748800000000000 * 824969712459 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G033082F02LogY * q11EdgeS001G033082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G033082F02LogY) * q11EdgeS001G033082F02LogP6) / ((1 : Rat) - (q11EdgeS001G033082F02LogY ^ 2))))) + ((q11EdgeS001G033082F02LogUp - q11EdgeS001G033082F02LogDown) / q11EdgeS001G033082F02LogDown)) = N3.frac (-161446247139026790224373479116029760905150265635316159309522470089247206286446705055251031129342599675930764100492341819895413802448557242181531013607183075330301) (561992547307276311747163039852045173389758538772337914912376272549208836556113551615865497437327131076870477002904691971684684234933508415543877356748800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G033082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (561992547307276311747163039852045173389758538772337914912376272549208836556113551615865497437327131076870477002904691971684684234933508415543877356748800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1097641693959524046381177812211025729276872146039722490063234907322673508898659280499737299682279552884512650396298226507196648896354508624109135462400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-161446247139026790224373479116029760905150265635316159309522470089247206286446705055251031129342599675930764100492341819895413802448557242181531013607183075330301 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 561992547307276311747163039852045173389758538772337914912376272549208836556113551615865497437327131076870477002904691971684684234933508415543877356748800000000000) * (1097641693959524046381177812211025729276872146039722490063234907322673508898659280499737299682279552884512650396298226507196648896354508624109135462400000000000000000000 : Int) = (3488811525722020524570850345259314585159560727126418562225325879134859016824901569021330066027350854967300859506291537826792158173768246152008501247781947271465728383791 : Int) * 561992547307276311747163039852045173389758538772337914912376272549208836556113551615865497437327131076870477002904691971684684234933508415543877356748800000000000 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G033082F02LogY * q11EdgeS001G033082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G033082F02LogY) * q11EdgeS001G033082F02LogP6) / ((1 : Rat) - (q11EdgeS001G033082F02LogY ^ 2))))) + ((q11EdgeS001G033082F02LogUp - q11EdgeS001G033082F02LogDown) / q11EdgeS001G033082F02LogDown)) + ((q11EdgeS001G033082F02LogK : Rat) * L2.hi)) = N3.frac (3488811525722020524570850345259314585159560727126418562225325879134859016824901569021330066027350854967300859506291537826792158173768246152008501247781947271465728383791) (1097641693959524046381177812211025729276872146039722490063234907322673508898659280499737299682279552884512650396298226507196648896354508624109135462400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1097641693959524046381177812211025729276872146039722490063234907322673508898659280499737299682279552884512650396298226507196648896354508624109135462400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3494755037740 : Int) * 1097641693959524046381177812211025729276872146039722490063234907322673508898659280499737299682279552884512650396298226507196648896354508624109135462400000000000000000000 ≤ (3488811525675266083707932592766572572335327273893778262451876028948021895609724657392356698473510314422067960065517005815657872561124722848782074204535646859746170987729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 367840536343063297264476845744856986431564767199869926659190388305266406373352228195971376788178070509732137930552952610479941753561130940125090000615232901138511560704 rfl
  have hInt115 : (3488811525675266083707932592766572572335327273893778262451876028948021895609724657392356698473510314422067960065517005815657872561124722848782074204535646859746170987729 : Int) * 1099511627776 < ((3494755037740 : Int)+1) * 1097641693959524046381177812211025729276872146039722490063234907322673508898659280499737299682279552884512650396298226507196648896354508624109135462400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 729801157616460749116700966466168742845307378839852563404044519017407102525307052303765922894101482374780512465745273896716707142793377683984045461784767098861488439295 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G033082F02LogY * q11EdgeS001G033082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G033082F02LogY) * q11EdgeS001G033082F02LogP6) / ((1 : Rat) - (q11EdgeS001G033082F02LogY ^ 2))))) + ((q11EdgeS001G033082F02LogK : Rat) * L2.lo))) = N3.frac (3494755037740) 1099511627776 := root129_rdn_cert (3494755037740 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1097641693959524046381177812211025729276872146039722490063234907322673508898659280499737299682279552884512650396298226507196648896354508624109135462400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3494755037788 : Int)-1) * 1097641693959524046381177812211025729276872146039722490063234907322673508898659280499737299682279552884512650396298226507196648896354508624109135462400000000000000000000 < (3488811525722020524570850345259314585159560727126418562225325879134859016824901569021330066027350854967300859506291537826792158173768246152008501247781947271465728383791 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 185732299188861237451371817822238853672479121535361699719770620420600749121377167583874346949790906091763367071413636852815157179176456627242236247484772659528063778815 rfl
  have hInt119 : (3488811525722020524570850345259314585159560727126418562225325879134859016824901569021330066027350854967300859506291537826792158173768246152008501247781947271465728383791 : Int) * 1099511627776 ≤ (3494755037788 : Int) * 1097641693959524046381177812211025729276872146039722490063234907322673508898659280499737299682279552884512650396298226507196648896354508624109135462400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 911909394770662808929805994388786875604393024504360790343464286902072759777282112915862952732488646792749283324884589654381491717178051996866899214915227340471936221184 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G033082F02LogY * q11EdgeS001G033082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G033082F02LogY) * q11EdgeS001G033082F02LogP6) / ((1 : Rat) - (q11EdgeS001G033082F02LogY ^ 2))))) + ((q11EdgeS001G033082F02LogUp - q11EdgeS001G033082F02LogDown) / q11EdgeS001G033082F02LogDown)) + ((q11EdgeS001G033082F02LogK : Rat) * L2.hi))) = N3.frac (3494755037788) 1099511627776 := root129_rup_cert (3494755037788 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G033082F02LogPositive.lo = N3.frac (873688759435) (274877906944) := rfl
  have hBridge122 : q11EdgeS001G033082F02LogPositive.hi = N3.frac (873688759447) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3494755037740 : Int) * 274877906944 = (873688759435 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G033082F02LogY * q11EdgeS001G033082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G033082F02LogY) * q11EdgeS001G033082F02LogP6) / ((1 : Rat) - (q11EdgeS001G033082F02LogY ^ 2))))) + ((q11EdgeS001G033082F02LogK : Rat) * L2.lo))) = q11EdgeS001G033082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3494755037788 : Int) * 274877906944 = (873688759447 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G033082F02LogY * q11EdgeS001G033082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G033082F02LogY) * q11EdgeS001G033082F02LogP6) / ((1 : Rat) - (q11EdgeS001G033082F02LogY ^ 2))))) + ((q11EdgeS001G033082F02LogUp - q11EdgeS001G033082F02LogDown) / q11EdgeS001G033082F02LogDown)) + ((q11EdgeS001G033082F02LogK : Rat) * L2.hi))) = q11EdgeS001G033082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G033082F02LogValue : QI := ⟨((873688759435 : Rat) / 274877906944), ((873688759447 : Rat) / 274877906944)⟩
theorem q11EdgeS001G033082F02LogValue_exact : logI q11EdgeS001G033082F02LogArgument = q11EdgeS001G033082F02LogValue := by
  refine q11LogI082_exact q11EdgeS001G033082F02LogArgument q11EdgeS001G033082F02LogK q11EdgeS001G033082F02LogPositive q11EdgeS001G033082F02LogValue q11EdgeS001G033082F02LogK_exact q11EdgeS001G033082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082F02LogArgument = N3.frac (604073811230587288313463464723941424687887241) (25159491064179920738934272409712206025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25159491064179920738934272409712206025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25159491064179920738934272409712206024999999 rfl
  have hInt7 : (0 : Int) * 25159491064179920738934272409712206025000000 < (604073811230587288313463464723941424687887241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 604073811230587288313463464723941424687887240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G033082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G033082F02LogPositive.lo = N3.frac (873688759435) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G033082F02LogPositive.hi = N3.frac (873688759447) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G033082F02LogValue.lo = N3.frac (873688759435) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G033082F02LogValue.hi = N3.frac (873688759447) (274877906944) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (873688759435 : Int) * 274877906944 = (873688759435 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G033082F02LogPositive.lo = q11EdgeS001G033082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (873688759447 : Int) * 274877906944 = (873688759447 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G033082F02LogPositive.hi = q11EdgeS001G033082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G033082F02AtanMagnitude : Rat := ((24569417627367228400829 : Rat) / 646164594050000000000)
def q11EdgeS001G033082F02AtanReduced : Rat := ((646164594050000000000 : Rat) / 24569417627367228400829)
def q11EdgeS001G033082F02AtanRatio : Rat := ((646164594050000000000 : Rat) / 24569417627367228400829)
def q11EdgeS001G033082F02AtanDown : Rat := ((28916659539 : Rat) / 1099511627776)
def q11EdgeS001G033082F02AtanUp : Rat := ((7229164885 : Rat) / 274877906944)
def q11EdgeS001G033082F02AtanIndex : Nat := 0
theorem q11EdgeS001G033082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G033082F02AtanArgument = q11EdgeS001G033082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G033082F02AtanArgument = N3.frac (24569417627367228400829) (646164594050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (646164594050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 646164594049999999999 rfl
  have hInt5 : (0 : Int) * 646164594050000000000 ≤ (24569417627367228400829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24569417627367228400829 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G033082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G033082F02AtanMagnitude = N3.frac (24569417627367228400829) (646164594050000000000) := rfl
  have hInt8 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24569417627367228400829 : Int) * 646164594050000000000 = (24569417627367228400829 : Int) * 646164594050000000000 := rfl
  have hBridge11 : q11EdgeS001G033082F02AtanArgument = q11EdgeS001G033082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G033082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G033082F02AtanMagnitude = q11EdgeS001G033082F02AtanReduced := by
  have hBridge1 : q11EdgeS001G033082F02AtanMagnitude = N3.frac (24569417627367228400829) (646164594050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (646164594050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 646164594049999999999 rfl
  have hInt5 : (1 : Int) * 646164594050000000000 < (24569417627367228400829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23923253033317228400828 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G033082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24569417627367228400829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24569417627367228400829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 646164594050000000000 * (24569417627367228400829 : Int) = (646164594050000000000 : Int) * 1 * (24569417627367228400829 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G033082F02AtanMagnitude) = N3.frac (646164594050000000000) (24569417627367228400829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G033082F02AtanReduced = N3.frac (646164594050000000000) (24569417627367228400829) := rfl
  have hInt14 : (24569417627367228400829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24569417627367228400829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (646164594050000000000 : Int) * 24569417627367228400829 = (646164594050000000000 : Int) * 24569417627367228400829 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G033082F02AtanMagnitude) = q11EdgeS001G033082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G033082F02AtanIndex_exact : atIdx q11EdgeS001G033082F02AtanReduced = q11EdgeS001G033082F02AtanIndex := by
  have hBridge1 : q11EdgeS001G033082F02AtanReduced = N3.frac (646164594050000000000) (24569417627367228400829) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24569417627367228400829 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24569417627367228400828 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (646164594050000000000 : Int) * 8 < (1 : Int) * 24569417627367228400829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19400100874967228400828 rfl
  have hBridge13 : q11EdgeS001G033082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G033082F02AtanIndex]
theorem q11EdgeS001G033082F02AtanRatio_exact : (q11EdgeS001G033082F02AtanReduced - (q11EdgeS001G033082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G033082F02AtanReduced * ((q11EdgeS001G033082F02AtanIndex : Rat) / 4)) = q11EdgeS001G033082F02AtanRatio := by
  have hBridge1 : q11EdgeS001G033082F02AtanReduced = N3.frac (646164594050000000000) (24569417627367228400829) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G033082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G033082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G033082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G033082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24569417627367228400829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24569417627367228400829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((646164594050000000000 : Int) * 1 - (0 : Int) * 24569417627367228400829) * (24569417627367228400829 : Int) = (646164594050000000000 : Int) * 24569417627367228400829 * 1 := rfl
  have hBridge16 : (q11EdgeS001G033082F02AtanReduced - ((q11EdgeS001G033082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (646164594050000000000) (24569417627367228400829) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24569417627367228400829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (646164594050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24569417627367228400829 * 1 := rfl
  have hBridge22 : (q11EdgeS001G033082F02AtanReduced * ((q11EdgeS001G033082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G033082F02AtanReduced * ((q11EdgeS001G033082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24569417627367228400829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24569417627367228400829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (646164594050000000000 : Int) * 1 * (24569417627367228400829 : Int) = (646164594050000000000 : Int) * 24569417627367228400829 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G033082F02AtanReduced - ((q11EdgeS001G033082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G033082F02AtanReduced * ((q11EdgeS001G033082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (646164594050000000000) (24569417627367228400829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G033082F02AtanRatio = N3.frac (646164594050000000000) (24569417627367228400829) := rfl
  have hInt35 : (24569417627367228400829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24569417627367228400829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (646164594050000000000 : Int) * 24569417627367228400829 = (646164594050000000000 : Int) * 24569417627367228400829 := rfl
  have hBridge38 : ((q11EdgeS001G033082F02AtanReduced - ((q11EdgeS001G033082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G033082F02AtanReduced * ((q11EdgeS001G033082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G033082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G033082F02AtanDown_exact : rdn q11EdgeS001G033082F02AtanRatio = q11EdgeS001G033082F02AtanDown := by
  have hBridge1 : q11EdgeS001G033082F02AtanRatio = N3.frac (646164594050000000000) (24569417627367228400829) := rfl
  have hInt2 : 0 < (24569417627367228400829 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (28916659539 : Int) * 24569417627367228400829 ≤ (646164594050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13050431739976381642169 rfl
  have hInt4 : (646164594050000000000 : Int) * 1099511627776 < ((28916659539 : Int)+1) * 24569417627367228400829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11518985887390846758659 rfl
  have hBridge5 : (rdn q11EdgeS001G033082F02AtanRatio) = N3.frac (28916659539) 1099511627776 := root129_rdn_cert (28916659539 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G033082F02AtanDown = N3.frac (28916659539) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28916659539 : Int) * 1099511627776 = (28916659539 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G033082F02AtanRatio) = q11EdgeS001G033082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G033082F02AtanUp_exact : rup q11EdgeS001G033082F02AtanRatio = q11EdgeS001G033082F02AtanUp := by
  have hBridge1 : q11EdgeS001G033082F02AtanRatio = N3.frac (646164594050000000000) (24569417627367228400829) := rfl
  have hInt2 : 0 < (24569417627367228400829 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((28916659540 : Int)-1) * 24569417627367228400829 < (646164594050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13050431739976381642168 rfl
  have hInt4 : (646164594050000000000 : Int) * 1099511627776 ≤ (28916659540 : Int) * 24569417627367228400829 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11518985887390846758660 rfl
  have hBridge5 : (rup q11EdgeS001G033082F02AtanRatio) = N3.frac (28916659540) 1099511627776 := root129_rup_cert (28916659540 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G033082F02AtanUp = N3.frac (7229164885) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28916659540 : Int) * 274877906944 = (7229164885 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G033082F02AtanRatio) = q11EdgeS001G033082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G033082F02AtanH0 : Rat := ((993937087732632673782151993969443764858618003498430763309585833993111802106409783663080717405571613711554077671183153875397 : Rat) / (385 * 2 ^ 400))
def q11EdgeS001G033082F02AtanH1 : Rat := ((822013900218502155304954790767260065796208693520530967525706296936637442697450928739606715201142409 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS001G033082F02AtanH2 : Rat := ((135980046358509155247554085624073118515098107389768737877819706394904809077 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G033082F02AtanH3 : Rat := ((16067874338775304167216487820610671365864543804535 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G033082F02AtanH4 : Rat := ((13290658456970870964535247 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G033082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G033082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G033082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G033082F02AtanP1 : Rat := ((836173198894439692521 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G033082F02AtanP2 : Rat := ((699185618549360201026864867873061023335441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G033082F02AtanP3 : Rat := ((584640275283406009816951412751008654812546320681539453881936761 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G033082F02AtanP4 : Rat := ((488860529186251427620942124964906413734893687430560142679098588170221454344806664481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G033082F02AtanP5 : Rat := ((408772072502896455276872781666694194537364429425402998429332250784269872224126068963437092729577252046601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G033082F02AtanP6 : Rat := ((341804251483456760112389313625142373490734066712620525736423787764464331491530073455957018421110274444227645122875916403171121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G033082F02AtanH6_exact : hsum (-q11EdgeS001G033082F02AtanDown ^ 2) 6 0 = q11EdgeS001G033082F02AtanH6 := by
  have hBridge1 : q11EdgeS001G033082F02AtanDown = N3.frac (28916659539) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28916659539 : Int) * (28916659539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (836173198894439692521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G033082F02AtanDown * q11EdgeS001G033082F02AtanDown) = N3.frac (836173198894439692521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F02AtanDown ^ 2) = (q11EdgeS001G033082F02AtanDown * q11EdgeS001G033082F02AtanDown) := pow_two q11EdgeS001G033082F02AtanDown
  have hBridge8 : (q11EdgeS001G033082F02AtanDown ^ 2) = N3.frac (836173198894439692521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082F02AtanDown ^ 2)) = N3.frac (-836173198894439692521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (836173198894439692521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G033082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G033082F02AtanH5_exact : hsum (-q11EdgeS001G033082F02AtanDown ^ 2) 5 1 = q11EdgeS001G033082F02AtanH5 := by
  have hBridge1 : q11EdgeS001G033082F02AtanDown = N3.frac (28916659539) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28916659539 : Int) * (28916659539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (836173198894439692521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G033082F02AtanDown * q11EdgeS001G033082F02AtanDown) = N3.frac (836173198894439692521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F02AtanDown ^ 2) = (q11EdgeS001G033082F02AtanDown * q11EdgeS001G033082F02AtanDown) := pow_two q11EdgeS001G033082F02AtanDown
  have hBridge8 : (q11EdgeS001G033082F02AtanDown ^ 2) = N3.frac (836173198894439692521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082F02AtanDown ^ 2)) = N3.frac (-836173198894439692521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (836173198894439692521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-836173198894439692521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G033082F02AtanDown ^ 2)) * q11EdgeS001G033082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G033082F02AtanDown ^ 2)) * q11EdgeS001G033082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G033082F02AtanDown ^ 2)) * q11EdgeS001G033082F02AtanH6)) = q11EdgeS001G033082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082F02AtanDown ^ 2) 5 0 q11EdgeS001G033082F02AtanH6 q11EdgeS001G033082F02AtanH5 q11EdgeS001G033082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ed968004a4835fa0 : q11EdgeS001G033082F02AtanH4 = N3.frac (13290658456970870964535247) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G033082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F02AtanH4_exact : hsum (-q11EdgeS001G033082F02AtanDown ^ 2) 4 2 = q11EdgeS001G033082F02AtanH4 := by
  have hBridge1 : q11EdgeS001G033082F02AtanDown = N3.frac (28916659539) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28916659539 : Int) * (28916659539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (836173198894439692521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G033082F02AtanDown * q11EdgeS001G033082F02AtanDown) = N3.frac (836173198894439692521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F02AtanDown ^ 2) = (q11EdgeS001G033082F02AtanDown * q11EdgeS001G033082F02AtanDown) := pow_two q11EdgeS001G033082F02AtanDown
  have hBridge8 : (q11EdgeS001G033082F02AtanDown ^ 2) = N3.frac (836173198894439692521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082F02AtanDown ^ 2)) = N3.frac (-836173198894439692521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (836173198894439692521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082F02AtanH4 = N3.frac (13290658456970870964535247) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ed968004a4835fa0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-836173198894439692521 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-836173198894439692521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G033082F02AtanDown ^ 2)) * q11EdgeS001G033082F02AtanH5) = N3.frac (-836173198894439692521) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-836173198894439692521 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13290658456970870964535247 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G033082F02AtanDown ^ 2)) * q11EdgeS001G033082F02AtanH5)) = N3.frac (13290658456970870964535247) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13290658456970870964535247 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13290658456970870964535247 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G033082F02AtanDown ^ 2)) * q11EdgeS001G033082F02AtanH5)) = q11EdgeS001G033082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082F02AtanDown ^ 2) 4 1 q11EdgeS001G033082F02AtanH5 q11EdgeS001G033082F02AtanH4 q11EdgeS001G033082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_08b6137d0c64f752 : q11EdgeS001G033082F02AtanH3 = N3.frac (16067874338775304167216487820610671365864543804535) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G033082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F02AtanH3_exact : hsum (-q11EdgeS001G033082F02AtanDown ^ 2) 3 3 = q11EdgeS001G033082F02AtanH3 := by
  have hBridge1 : q11EdgeS001G033082F02AtanDown = N3.frac (28916659539) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28916659539 : Int) * (28916659539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (836173198894439692521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G033082F02AtanDown * q11EdgeS001G033082F02AtanDown) = N3.frac (836173198894439692521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F02AtanDown ^ 2) = (q11EdgeS001G033082F02AtanDown * q11EdgeS001G033082F02AtanDown) := pow_two q11EdgeS001G033082F02AtanDown
  have hBridge8 : (q11EdgeS001G033082F02AtanDown ^ 2) = N3.frac (836173198894439692521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082F02AtanDown ^ 2)) = N3.frac (-836173198894439692521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (836173198894439692521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082F02AtanH3 = N3.frac (16067874338775304167216487820610671365864543804535) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_08b6137d0c64f752
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082F02AtanH4 = N3.frac (13290658456970870964535247) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ed968004a4835fa0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-836173198894439692521 : Int) * (13290658456970870964535247 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1234810266375419003435048466920264335816309743 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082F02AtanDown ^ 2)) * q11EdgeS001G033082F02AtanH4) = N3.frac (-1234810266375419003435048466920264335816309743) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1234810266375419003435048466920264335816309743 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16067874338775304167216487820610671365864543804535 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G033082F02AtanDown ^ 2)) * q11EdgeS001G033082F02AtanH4)) = N3.frac (16067874338775304167216487820610671365864543804535) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16067874338775304167216487820610671365864543804535 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16067874338775304167216487820610671365864543804535 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G033082F02AtanDown ^ 2)) * q11EdgeS001G033082F02AtanH4)) = q11EdgeS001G033082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082F02AtanDown ^ 2) 3 2 q11EdgeS001G033082F02AtanH4 q11EdgeS001G033082F02AtanH3 q11EdgeS001G033082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_754dd9ff79a23693 : q11EdgeS001G033082F02AtanH2 = N3.frac (135980046358509155247554085624073118515098107389768737877819706394904809077) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G033082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F02AtanH2_exact : hsum (-q11EdgeS001G033082F02AtanDown ^ 2) 2 4 = q11EdgeS001G033082F02AtanH2 := by
  have hBridge1 : q11EdgeS001G033082F02AtanDown = N3.frac (28916659539) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28916659539 : Int) * (28916659539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (836173198894439692521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G033082F02AtanDown * q11EdgeS001G033082F02AtanDown) = N3.frac (836173198894439692521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F02AtanDown ^ 2) = (q11EdgeS001G033082F02AtanDown * q11EdgeS001G033082F02AtanDown) := pow_two q11EdgeS001G033082F02AtanDown
  have hBridge8 : (q11EdgeS001G033082F02AtanDown ^ 2) = N3.frac (836173198894439692521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082F02AtanDown ^ 2)) = N3.frac (-836173198894439692521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (836173198894439692521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082F02AtanH2 = N3.frac (135980046358509155247554085624073118515098107389768737877819706394904809077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_754dd9ff79a23693
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082F02AtanH3 = N3.frac (16067874338775304167216487820610671365864543804535) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_08b6137d0c64f752
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-836173198894439692521 : Int) * (16067874338775304167216487820610671365864543804535 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-13435525885287626071964386626321440723630533930784379508794220925382735 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082F02AtanDown ^ 2)) * q11EdgeS001G033082F02AtanH3) = N3.frac (-13435525885287626071964386626321440723630533930784379508794220925382735) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-13435525885287626071964386626321440723630533930784379508794220925382735 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135980046358509155247554085624073118515098107389768737877819706394904809077 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G033082F02AtanDown ^ 2)) * q11EdgeS001G033082F02AtanH3)) = N3.frac (135980046358509155247554085624073118515098107389768737877819706394904809077) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135980046358509155247554085624073118515098107389768737877819706394904809077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135980046358509155247554085624073118515098107389768737877819706394904809077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G033082F02AtanDown ^ 2)) * q11EdgeS001G033082F02AtanH3)) = q11EdgeS001G033082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082F02AtanDown ^ 2) 2 3 q11EdgeS001G033082F02AtanH3 q11EdgeS001G033082F02AtanH2 q11EdgeS001G033082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9c5ea2f5902d1c35 : q11EdgeS001G033082F02AtanH1 = N3.frac (822013900218502155304954790767260065796208693520530967525706296936637442697450928739606715201142409) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G033082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F02AtanH1_exact : hsum (-q11EdgeS001G033082F02AtanDown ^ 2) 1 5 = q11EdgeS001G033082F02AtanH1 := by
  have hBridge1 : q11EdgeS001G033082F02AtanDown = N3.frac (28916659539) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28916659539 : Int) * (28916659539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (836173198894439692521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G033082F02AtanDown * q11EdgeS001G033082F02AtanDown) = N3.frac (836173198894439692521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F02AtanDown ^ 2) = (q11EdgeS001G033082F02AtanDown * q11EdgeS001G033082F02AtanDown) := pow_two q11EdgeS001G033082F02AtanDown
  have hBridge8 : (q11EdgeS001G033082F02AtanDown ^ 2) = N3.frac (836173198894439692521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082F02AtanDown ^ 2)) = N3.frac (-836173198894439692521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (836173198894439692521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082F02AtanH1 = N3.frac (822013900218502155304954790767260065796208693520530967525706296936637442697450928739606715201142409) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9c5ea2f5902d1c35
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082F02AtanH2 = N3.frac (135980046358509155247554085624073118515098107389768737877819706394904809077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_754dd9ff79a23693
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-836173198894439692521 : Int) * (135980046358509155247554085624073118515098107389768737877819706394904809077 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-113702870349408805709522036005832775277515862260116301301574024972383909365227673077896089813117 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082F02AtanDown ^ 2)) * q11EdgeS001G033082F02AtanH2) = N3.frac (-113702870349408805709522036005832775277515862260116301301574024972383909365227673077896089813117) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-113702870349408805709522036005832775277515862260116301301574024972383909365227673077896089813117 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822013900218502155304954790767260065796208693520530967525706296936637442697450928739606715201142409 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G033082F02AtanDown ^ 2)) * q11EdgeS001G033082F02AtanH2)) = N3.frac (822013900218502155304954790767260065796208693520530967525706296936637442697450928739606715201142409) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822013900218502155304954790767260065796208693520530967525706296936637442697450928739606715201142409 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822013900218502155304954790767260065796208693520530967525706296936637442697450928739606715201142409 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G033082F02AtanDown ^ 2)) * q11EdgeS001G033082F02AtanH2)) = q11EdgeS001G033082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082F02AtanDown ^ 2) 1 4 q11EdgeS001G033082F02AtanH2 q11EdgeS001G033082F02AtanH1 q11EdgeS001G033082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_916f236839dafa02 : q11EdgeS001G033082F02AtanH0 = N3.frac (993937087732632673782151993969443764858618003498430763309585833993111802106409783663080717405571613711554077671183153875397) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G033082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F02AtanH0_exact : hsum (-q11EdgeS001G033082F02AtanDown ^ 2) 0 6 = q11EdgeS001G033082F02AtanH0 := by
  have hBridge1 : q11EdgeS001G033082F02AtanDown = N3.frac (28916659539) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28916659539 : Int) * (28916659539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (836173198894439692521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G033082F02AtanDown * q11EdgeS001G033082F02AtanDown) = N3.frac (836173198894439692521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F02AtanDown ^ 2) = (q11EdgeS001G033082F02AtanDown * q11EdgeS001G033082F02AtanDown) := pow_two q11EdgeS001G033082F02AtanDown
  have hBridge8 : (q11EdgeS001G033082F02AtanDown ^ 2) = N3.frac (836173198894439692521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082F02AtanDown ^ 2)) = N3.frac (-836173198894439692521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (836173198894439692521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082F02AtanH0 = N3.frac (993937087732632673782151993969443764858618003498430763309585833993111802106409783663080717405571613711554077671183153875397) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_916f236839dafa02
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082F02AtanH1 = N3.frac (822013900218502155304954790767260065796208693520530967525706296936637442697450928739606715201142409) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9c5ea2f5902d1c35
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-836173198894439692521 : Int) * (822013900218502155304954790767260065796208693520530967525706296936637442697450928739606715201142409 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-229115330827133235376887251715806758318726740820289130218018275037532370074076269332743607281451391268643538324631074363 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082F02AtanDown ^ 2)) * q11EdgeS001G033082F02AtanH1) = N3.frac (-229115330827133235376887251715806758318726740820289130218018275037532370074076269332743607281451391268643538324631074363) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-229115330827133235376887251715806758318726740820289130218018275037532370074076269332743607281451391268643538324631074363 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993937087732632673782151993969443764858618003498430763309585833993111802106409783663080717405571613711554077671183153875397 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G033082F02AtanDown ^ 2)) * q11EdgeS001G033082F02AtanH1)) = N3.frac (993937087732632673782151993969443764858618003498430763309585833993111802106409783663080717405571613711554077671183153875397) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993937087732632673782151993969443764858618003498430763309585833993111802106409783663080717405571613711554077671183153875397 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993937087732632673782151993969443764858618003498430763309585833993111802106409783663080717405571613711554077671183153875397 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G033082F02AtanDown ^ 2)) * q11EdgeS001G033082F02AtanH1)) = q11EdgeS001G033082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082F02AtanDown ^ 2) 0 5 q11EdgeS001G033082F02AtanH1 q11EdgeS001G033082F02AtanH0 q11EdgeS001G033082F02AtanH1_exact hBridge33
theorem q11EdgeS001G033082F02AtanP0_exact : (q11EdgeS001G033082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G033082F02AtanP0 := by
  have hBridge1 : q11EdgeS001G033082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G033082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a970a66bd7405f90 : q11EdgeS001G033082F02AtanP1 = N3.frac (836173198894439692521) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G033082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F02AtanP1_exact : (q11EdgeS001G033082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G033082F02AtanP1 := by
  have hBridge1 : q11EdgeS001G033082F02AtanP1 = N3.frac (836173198894439692521) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a970a66bd7405f90
  have hBridge2 : q11EdgeS001G033082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G033082F02AtanDown = N3.frac (28916659539) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28916659539 : Int) * (28916659539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (836173198894439692521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G033082F02AtanDown * q11EdgeS001G033082F02AtanDown) = N3.frac (836173198894439692521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082F02AtanDown ^ 2) = (q11EdgeS001G033082F02AtanDown * q11EdgeS001G033082F02AtanDown) := pow_two q11EdgeS001G033082F02AtanDown
  have hBridge10 : (q11EdgeS001G033082F02AtanDown ^ 2) = N3.frac (836173198894439692521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (836173198894439692521 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (836173198894439692521 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082F02AtanP0 * (q11EdgeS001G033082F02AtanDown ^ 2)) = N3.frac (836173198894439692521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (836173198894439692521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (836173198894439692521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082F02AtanP0 * (q11EdgeS001G033082F02AtanDown ^ 2)) = q11EdgeS001G033082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082F02AtanDown ^ 2) 0 q11EdgeS001G033082F02AtanP0 q11EdgeS001G033082F02AtanP1 q11EdgeS001G033082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_315f1bae213cf616 : q11EdgeS001G033082F02AtanP2 = N3.frac (699185618549360201026864867873061023335441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G033082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F02AtanP2_exact : (q11EdgeS001G033082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G033082F02AtanP2 := by
  have hBridge1 : q11EdgeS001G033082F02AtanP2 = N3.frac (699185618549360201026864867873061023335441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_315f1bae213cf616
  have hBridge2 : q11EdgeS001G033082F02AtanP1 = N3.frac (836173198894439692521) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a970a66bd7405f90
  have hBridge3 : q11EdgeS001G033082F02AtanDown = N3.frac (28916659539) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28916659539 : Int) * (28916659539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (836173198894439692521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G033082F02AtanDown * q11EdgeS001G033082F02AtanDown) = N3.frac (836173198894439692521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082F02AtanDown ^ 2) = (q11EdgeS001G033082F02AtanDown * q11EdgeS001G033082F02AtanDown) := pow_two q11EdgeS001G033082F02AtanDown
  have hBridge10 : (q11EdgeS001G033082F02AtanDown ^ 2) = N3.frac (836173198894439692521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (836173198894439692521 : Int) * (836173198894439692521 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (699185618549360201026864867873061023335441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082F02AtanP1 * (q11EdgeS001G033082F02AtanDown ^ 2)) = N3.frac (699185618549360201026864867873061023335441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (699185618549360201026864867873061023335441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (699185618549360201026864867873061023335441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082F02AtanP1 * (q11EdgeS001G033082F02AtanDown ^ 2)) = q11EdgeS001G033082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082F02AtanDown ^ 2) 1 q11EdgeS001G033082F02AtanP1 q11EdgeS001G033082F02AtanP2 q11EdgeS001G033082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3cf90d8251ad9049 : q11EdgeS001G033082F02AtanP3 = N3.frac (584640275283406009816951412751008654812546320681539453881936761) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G033082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F02AtanP3_exact : (q11EdgeS001G033082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G033082F02AtanP3 := by
  have hBridge1 : q11EdgeS001G033082F02AtanP3 = N3.frac (584640275283406009816951412751008654812546320681539453881936761) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3cf90d8251ad9049
  have hBridge2 : q11EdgeS001G033082F02AtanP2 = N3.frac (699185618549360201026864867873061023335441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_315f1bae213cf616
  have hBridge3 : q11EdgeS001G033082F02AtanDown = N3.frac (28916659539) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28916659539 : Int) * (28916659539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (836173198894439692521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G033082F02AtanDown * q11EdgeS001G033082F02AtanDown) = N3.frac (836173198894439692521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082F02AtanDown ^ 2) = (q11EdgeS001G033082F02AtanDown * q11EdgeS001G033082F02AtanDown) := pow_two q11EdgeS001G033082F02AtanDown
  have hBridge10 : (q11EdgeS001G033082F02AtanDown ^ 2) = N3.frac (836173198894439692521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (699185618549360201026864867873061023335441 : Int) * (836173198894439692521 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (584640275283406009816951412751008654812546320681539453881936761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082F02AtanP2 * (q11EdgeS001G033082F02AtanDown ^ 2)) = N3.frac (584640275283406009816951412751008654812546320681539453881936761) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (584640275283406009816951412751008654812546320681539453881936761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (584640275283406009816951412751008654812546320681539453881936761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082F02AtanP2 * (q11EdgeS001G033082F02AtanDown ^ 2)) = q11EdgeS001G033082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082F02AtanDown ^ 2) 2 q11EdgeS001G033082F02AtanP2 q11EdgeS001G033082F02AtanP3 q11EdgeS001G033082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_edc85d88744f3c84 : q11EdgeS001G033082F02AtanP4 = N3.frac (488860529186251427620942124964906413734893687430560142679098588170221454344806664481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G033082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F02AtanP4_exact : (q11EdgeS001G033082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G033082F02AtanP4 := by
  have hBridge1 : q11EdgeS001G033082F02AtanP4 = N3.frac (488860529186251427620942124964906413734893687430560142679098588170221454344806664481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_edc85d88744f3c84
  have hBridge2 : q11EdgeS001G033082F02AtanP3 = N3.frac (584640275283406009816951412751008654812546320681539453881936761) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3cf90d8251ad9049
  have hBridge3 : q11EdgeS001G033082F02AtanDown = N3.frac (28916659539) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28916659539 : Int) * (28916659539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (836173198894439692521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G033082F02AtanDown * q11EdgeS001G033082F02AtanDown) = N3.frac (836173198894439692521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082F02AtanDown ^ 2) = (q11EdgeS001G033082F02AtanDown * q11EdgeS001G033082F02AtanDown) := pow_two q11EdgeS001G033082F02AtanDown
  have hBridge10 : (q11EdgeS001G033082F02AtanDown ^ 2) = N3.frac (836173198894439692521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (584640275283406009816951412751008654812546320681539453881936761 : Int) * (836173198894439692521 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (488860529186251427620942124964906413734893687430560142679098588170221454344806664481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082F02AtanP3 * (q11EdgeS001G033082F02AtanDown ^ 2)) = N3.frac (488860529186251427620942124964906413734893687430560142679098588170221454344806664481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (488860529186251427620942124964906413734893687430560142679098588170221454344806664481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (488860529186251427620942124964906413734893687430560142679098588170221454344806664481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082F02AtanP3 * (q11EdgeS001G033082F02AtanDown ^ 2)) = q11EdgeS001G033082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082F02AtanDown ^ 2) 3 q11EdgeS001G033082F02AtanP3 q11EdgeS001G033082F02AtanP4 q11EdgeS001G033082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c8d4240999e783b7 : q11EdgeS001G033082F02AtanP5 = N3.frac (408772072502896455276872781666694194537364429425402998429332250784269872224126068963437092729577252046601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G033082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F02AtanP5_exact : (q11EdgeS001G033082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G033082F02AtanP5 := by
  have hBridge1 : q11EdgeS001G033082F02AtanP5 = N3.frac (408772072502896455276872781666694194537364429425402998429332250784269872224126068963437092729577252046601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c8d4240999e783b7
  have hBridge2 : q11EdgeS001G033082F02AtanP4 = N3.frac (488860529186251427620942124964906413734893687430560142679098588170221454344806664481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_edc85d88744f3c84
  have hBridge3 : q11EdgeS001G033082F02AtanDown = N3.frac (28916659539) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28916659539 : Int) * (28916659539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (836173198894439692521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G033082F02AtanDown * q11EdgeS001G033082F02AtanDown) = N3.frac (836173198894439692521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082F02AtanDown ^ 2) = (q11EdgeS001G033082F02AtanDown * q11EdgeS001G033082F02AtanDown) := pow_two q11EdgeS001G033082F02AtanDown
  have hBridge10 : (q11EdgeS001G033082F02AtanDown ^ 2) = N3.frac (836173198894439692521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (488860529186251427620942124964906413734893687430560142679098588170221454344806664481 : Int) * (836173198894439692521 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (408772072502896455276872781666694194537364429425402998429332250784269872224126068963437092729577252046601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082F02AtanP4 * (q11EdgeS001G033082F02AtanDown ^ 2)) = N3.frac (408772072502896455276872781666694194537364429425402998429332250784269872224126068963437092729577252046601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (408772072502896455276872781666694194537364429425402998429332250784269872224126068963437092729577252046601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (408772072502896455276872781666694194537364429425402998429332250784269872224126068963437092729577252046601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082F02AtanP4 * (q11EdgeS001G033082F02AtanDown ^ 2)) = q11EdgeS001G033082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082F02AtanDown ^ 2) 4 q11EdgeS001G033082F02AtanP4 q11EdgeS001G033082F02AtanP5 q11EdgeS001G033082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_16f33339b4778b2f : q11EdgeS001G033082F02AtanP6 = N3.frac (341804251483456760112389313625142373490734066712620525736423787764464331491530073455957018421110274444227645122875916403171121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G033082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F02AtanP6_exact : (q11EdgeS001G033082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G033082F02AtanP6 := by
  have hBridge1 : q11EdgeS001G033082F02AtanP6 = N3.frac (341804251483456760112389313625142373490734066712620525736423787764464331491530073455957018421110274444227645122875916403171121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_16f33339b4778b2f
  have hBridge2 : q11EdgeS001G033082F02AtanP5 = N3.frac (408772072502896455276872781666694194537364429425402998429332250784269872224126068963437092729577252046601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c8d4240999e783b7
  have hBridge3 : q11EdgeS001G033082F02AtanDown = N3.frac (28916659539) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28916659539 : Int) * (28916659539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (836173198894439692521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G033082F02AtanDown * q11EdgeS001G033082F02AtanDown) = N3.frac (836173198894439692521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082F02AtanDown ^ 2) = (q11EdgeS001G033082F02AtanDown * q11EdgeS001G033082F02AtanDown) := pow_two q11EdgeS001G033082F02AtanDown
  have hBridge10 : (q11EdgeS001G033082F02AtanDown ^ 2) = N3.frac (836173198894439692521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (408772072502896455276872781666694194537364429425402998429332250784269872224126068963437092729577252046601 : Int) * (836173198894439692521 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (341804251483456760112389313625142373490734066712620525736423787764464331491530073455957018421110274444227645122875916403171121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082F02AtanP5 * (q11EdgeS001G033082F02AtanDown ^ 2)) = N3.frac (341804251483456760112389313625142373490734066712620525736423787764464331491530073455957018421110274444227645122875916403171121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (341804251483456760112389313625142373490734066712620525736423787764464331491530073455957018421110274444227645122875916403171121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (341804251483456760112389313625142373490734066712620525736423787764464331491530073455957018421110274444227645122875916403171121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082F02AtanP5 * (q11EdgeS001G033082F02AtanDown ^ 2)) = q11EdgeS001G033082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082F02AtanDown ^ 2) 5 q11EdgeS001G033082F02AtanP5 q11EdgeS001G033082F02AtanP6 q11EdgeS001G033082F02AtanP5_exact hBridge19
def q11EdgeS001G033082F02AtanSeries : QI := ⟨((451699930013765482579439638735920717624721148039755767382534965524850206321963010484902179676682426924223903002743610633277342523406966914094533854022179301789 : Rat) / (5005 * 2 ^ 520)), ((451699930029389834081381734474215599973544372411626005717741276838204962641749978557793579532650913591211969382486158218628491779527719887652677791733921011299 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G033082F02AtanShifted : QI := ⟨((451699930013765482579439638735920717624721148039755767382534965524850206321963010484902179676682426924223903002743610633277342523406966914094533854022179301789 : Rat) / (5005 * 2 ^ 520)), ((451699930029389834081381734474215599973544372411626005717741276838204962641749978557793579532650913591211969382486158218628491779527719887652677791733921011299 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G033082F02AtanPositive : QI := ⟨((506081684859291567869612206160350248811447292055151630342648232604528675899268314348511322204504463561172546112342140704844471978681968980889041366443371555752854732790093673 : Rat) / (95462799072265625 * 2 ^ 520)), ((506081684859589578726008650032052045083868828655653190000055804788259714283798099354194277163195710700515266027417805181325043140951688242244396301375282952069665961141545111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G033082F02AtanValue : QI := ⟨((1698198830765 : Rat) / 1099511627776), ((1698198830767 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_51af3a8603c671c6 : q11EdgeS001G033082F02AtanSeries.lo = N3.frac (451699930013765482579439638735920717624721148039755767382534965524850206321963010484902179676682426924223903002743610633277342523406966914094533854022179301789) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G033082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8ec1a4842145f41c : q11EdgeS001G033082F02AtanSeries.hi = N3.frac (451699930029389834081381734474215599973544372411626005717741276838204962641749978557793579532650913591211969382486158218628491779527719887652677791733921011299) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G033082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F02AtanSeries_exact : atser q11EdgeS001G033082F02AtanRatio = q11EdgeS001G033082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G033082F02AtanRatio q11EdgeS001G033082F02AtanDown q11EdgeS001G033082F02AtanUp q11EdgeS001G033082F02AtanH0 q11EdgeS001G033082F02AtanP6 q11EdgeS001G033082F02AtanSeries
    q11EdgeS001G033082F02AtanDown_exact q11EdgeS001G033082F02AtanUp_exact q11EdgeS001G033082F02AtanH0_exact q11EdgeS001G033082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082F02AtanDown = N3.frac (28916659539) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G033082F02AtanUp = N3.frac (7229164885) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G033082F02AtanH0 = N3.frac (993937087732632673782151993969443764858618003498430763309585833993111802106409783663080717405571613711554077671183153875397) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_916f236839dafa02
  have hBridge7 : q11EdgeS001G033082F02AtanP6 = N3.frac (341804251483456760112389313625142373490734066712620525736423787764464331491530073455957018421110274444227645122875916403171121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_16f33339b4778b2f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (28916659539 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28916659539 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G033082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (28916659539 : Int) * (993937087732632673782151993969443764858618003498430763309585833993111802106409783663080717405571613711554077671183153875397 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (28741340369149712487905740664364386517623029277220033303387186416676186852673794763803949389092785735379833414604765251927103477461983 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G033082F02AtanDown * q11EdgeS001G033082F02AtanH0) = N3.frac (28741340369149712487905740664364386517623029277220033303387186416676186852673794763803949389092785735379833414604765251927103477461983) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (28916659539 : Int) * (341804251483456760112389313625142373490734066712620525736423787764464331491530073455957018421110274444227645122875916403171121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (9883837169129854822997957157920135884633935978317760697223353922205808996449811196305570213100797136478583257829916695173124765913973219 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G033082F02AtanDown * q11EdgeS001G033082F02AtanP6) = N3.frac (9883837169129854822997957157920135884633935978317760697223353922205808996449811196305570213100797136478583257829916695173124765913973219) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (9883837169129854822997957157920135884633935978317760697223353922205808996449811196305570213100797136478583257829916695173124765913973219 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (9883837169129854822997957157920135884633935978317760697223353922205808996449811196305570213100797136478583257829916695173124765913973219 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G033082F02AtanDown * q11EdgeS001G033082F02AtanP6) / (13 : Rat)) = N3.frac (9883837169129854822997957157920135884633935978317760697223353922205808996449811196305570213100797136478583257829916695173124765913973219) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((28741340369149712487905740664364386517623029277220033303387186416676186852673794763803949389092785735379833414604765251927103477461983 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (9883837169129854822997957157920135884633935978317760697223353922205808996449811196305570213100797136478583257829916695173124765913973219 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (451699930013765482579439638735920717624721148039755767382534965524850206321963010484902179676682426924223903002743610633277342523406966914094533854022179301789 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G033082F02AtanDown * q11EdgeS001G033082F02AtanH0) - ((q11EdgeS001G033082F02AtanDown * q11EdgeS001G033082F02AtanP6) / (13 : Rat))) = N3.frac (451699930013765482579439638735920717624721148039755767382534965524850206321963010484902179676682426924223903002743610633277342523406966914094533854022179301789) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((28741340369149712487905740664364386517623029277220033303387186416676186852673794763803949389092785735379833414604765251927103477461983 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (9883837169129854822997957157920135884633935978317760697223353922205808996449811196305570213100797136478583257829916695173124765913973219 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (451699930013765482587050193356150705838429575051354272013703096228154882058824993005000652603948781545379192066831224428365851631936002769377839923775938680419 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G033082F02AtanDown * q11EdgeS001G033082F02AtanH0) + ((q11EdgeS001G033082F02AtanDown * q11EdgeS001G033082F02AtanP6) / (13 : Rat))) = N3.frac (451699930013765482587050193356150705838429575051354272013703096228154882058824993005000652603948781545379192066831224428365851631936002769377839923775938680419) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((7229164885 : Int) * 1099511627776 - (28916659539 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G033082F02AtanUp - q11EdgeS001G033082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((451699930013765482587050193356150705838429575051354272013703096228154882058824993005000652603948781545379192066831224428365851631936002769377839923775938680419 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (451699930029389834081381734474215599973544372411626005717741276838204962641749978557793579532650913591211969382486158218628491779527719887652677791733921011299 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G033082F02AtanDown * q11EdgeS001G033082F02AtanH0) + ((q11EdgeS001G033082F02AtanDown * q11EdgeS001G033082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G033082F02AtanUp - q11EdgeS001G033082F02AtanDown)) = N3.frac (451699930029389834081381734474215599973544372411626005717741276838204962641749978557793579532650913591211969382486158218628491779527719887652677791733921011299) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G033082F02AtanSeries.lo = N3.frac (451699930013765482579439638735920717624721148039755767382534965524850206321963010484902179676682426924223903002743610633277342523406966914094533854022179301789) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_51af3a8603c671c6
  have hBridge52 : q11EdgeS001G033082F02AtanSeries.hi = N3.frac (451699930029389834081381734474215599973544372411626005717741276838204962641749978557793579532650913591211969382486158218628491779527719887652677791733921011299) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ec1a4842145f41c
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (451699930013765482579439638735920717624721148039755767382534965524850206321963010484902179676682426924223903002743610633277342523406966914094533854022179301789 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (451699930013765482579439638735920717624721148039755767382534965524850206321963010484902179676682426924223903002743610633277342523406966914094533854022179301789 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G033082F02AtanDown * q11EdgeS001G033082F02AtanH0) - ((q11EdgeS001G033082F02AtanDown * q11EdgeS001G033082F02AtanP6) / (13 : Rat))) = q11EdgeS001G033082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (451699930029389834081381734474215599973544372411626005717741276838204962641749978557793579532650913591211969382486158218628491779527719887652677791733921011299 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (451699930029389834081381734474215599973544372411626005717741276838204962641749978557793579532650913591211969382486158218628491779527719887652677791733921011299 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G033082F02AtanDown * q11EdgeS001G033082F02AtanH0) + ((q11EdgeS001G033082F02AtanDown * q11EdgeS001G033082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G033082F02AtanUp - q11EdgeS001G033082F02AtanDown)) = q11EdgeS001G033082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_38c2868411472e33 : q11EdgeS001G033082F02AtanShifted.lo = N3.frac (451699930013765482579439638735920717624721148039755767382534965524850206321963010484902179676682426924223903002743610633277342523406966914094533854022179301789) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G033082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5729bbd17d231043 : q11EdgeS001G033082F02AtanShifted.hi = N3.frac (451699930029389834081381734474215599973544372411626005717741276838204962641749978557793579532650913591211969382486158218628491779527719887652677791733921011299) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G033082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F02AtanShifted_exact : atanS q11EdgeS001G033082F02AtanReduced = q11EdgeS001G033082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G033082F02AtanReduced q11EdgeS001G033082F02AtanRatio q11EdgeS001G033082F02AtanIndex q11EdgeS001G033082F02AtanSeries q11EdgeS001G033082F02AtanShifted
    q11EdgeS001G033082F02AtanIndex_exact q11EdgeS001G033082F02AtanRatio_exact q11EdgeS001G033082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082F02AtanSeries.lo = N3.frac (451699930013765482579439638735920717624721148039755767382534965524850206321963010484902179676682426924223903002743610633277342523406966914094533854022179301789) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_51af3a8603c671c6
  have hBridge5 : q11EdgeS001G033082F02AtanSeries.hi = N3.frac (451699930029389834081381734474215599973544372411626005717741276838204962641749978557793579532650913591211969382486158218628491779527719887652677791733921011299) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ec1a4842145f41c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (451699930013765482579439638735920717624721148039755767382534965524850206321963010484902179676682426924223903002743610633277342523406966914094533854022179301789 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (451699930013765482579439638735920717624721148039755767382534965524850206321963010484902179676682426924223903002743610633277342523406966914094533854022179301789 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G033082F02AtanSeries.lo) = N3.frac (451699930013765482579439638735920717624721148039755767382534965524850206321963010484902179676682426924223903002743610633277342523406966914094533854022179301789) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (451699930029389834081381734474215599973544372411626005717741276838204962641749978557793579532650913591211969382486158218628491779527719887652677791733921011299 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (451699930029389834081381734474215599973544372411626005717741276838204962641749978557793579532650913591211969382486158218628491779527719887652677791733921011299 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G033082F02AtanSeries.hi) = N3.frac (451699930029389834081381734474215599973544372411626005717741276838204962641749978557793579532650913591211969382486158218628491779527719887652677791733921011299) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G033082F02AtanShifted.lo = N3.frac (451699930013765482579439638735920717624721148039755767382534965524850206321963010484902179676682426924223903002743610633277342523406966914094533854022179301789) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_38c2868411472e33
  have hBridge17 : q11EdgeS001G033082F02AtanShifted.hi = N3.frac (451699930029389834081381734474215599973544372411626005717741276838204962641749978557793579532650913591211969382486158218628491779527719887652677791733921011299) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5729bbd17d231043
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (451699930013765482579439638735920717624721148039755767382534965524850206321963010484902179676682426924223903002743610633277342523406966914094533854022179301789 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (451699930013765482579439638735920717624721148039755767382534965524850206321963010484902179676682426924223903002743610633277342523406966914094533854022179301789 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G033082F02AtanSeries.lo) = q11EdgeS001G033082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (451699930029389834081381734474215599973544372411626005717741276838204962641749978557793579532650913591211969382486158218628491779527719887652677791733921011299 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (451699930029389834081381734474215599973544372411626005717741276838204962641749978557793579532650913591211969382486158218628491779527719887652677791733921011299 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G033082F02AtanSeries.hi) = q11EdgeS001G033082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G033082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f572e7f482c65f4c : q11EdgeS001G033082F02AtanPositive.lo = N3.frac (506081684859291567869612206160350248811447292055151630342648232604528675899268314348511322204504463561172546112342140704844471978681968980889041366443371555752854732790093673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G033082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d9f7eb1de1b69bbc : q11EdgeS001G033082F02AtanPositive.hi = N3.frac (506081684859589578726008650032052045083868828655653190000055804788259714283798099354194277163195710700515266027417805181325043140951688242244396301375282952069665961141545111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G033082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F02AtanPositive_exact : atanP q11EdgeS001G033082F02AtanMagnitude = q11EdgeS001G033082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G033082F02AtanMagnitude q11EdgeS001G033082F02AtanReduced q11EdgeS001G033082F02AtanShifted q11EdgeS001G033082F02AtanPositive
    q11EdgeS001G033082F02AtanReduced_exact q11EdgeS001G033082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082F02AtanMagnitude = N3.frac (24569417627367228400829) (646164594050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (646164594050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 646164594049999999999 rfl
  have hInt7 : (1 : Int) * 646164594050000000000 < (24569417627367228400829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23923253033317228400828 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G033082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G033082F02AtanShifted.lo = N3.frac (451699930013765482579439638735920717624721148039755767382534965524850206321963010484902179676682426924223903002743610633277342523406966914094533854022179301789) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_38c2868411472e33
  have hBridge24 : q11EdgeS001G033082F02AtanShifted.hi = N3.frac (451699930029389834081381734474215599973544372411626005717741276838204962641749978557793579532650913591211969382486158218628491779527719887652677791733921011299) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5729bbd17d231043
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (451699930029389834081381734474215599973544372411626005717741276838204962641749978557793579532650913591211969382486158218628491779527719887652677791733921011299 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (506081684859291567869612206160350248811447292055151630342648232604528675899268314348511322204504463561172546112342140704844471978681968980889041366443371555752854732790093673 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G033082F02AtanShifted.hi) = N3.frac (506081684859291567869612206160350248811447292055151630342648232604528675899268314348511322204504463561172546112342140704844471978681968980889041366443371555752854732790093673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (451699930013765482579439638735920717624721148039755767382534965524850206321963010484902179676682426924223903002743610633277342523406966914094533854022179301789 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (506081684859589578726008650032052045083868828655653190000055804788259714283798099354194277163195710700515266027417805181325043140951688242244396301375282952069665961141545111 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G033082F02AtanShifted.lo) = N3.frac (506081684859589578726008650032052045083868828655653190000055804788259714283798099354194277163195710700515266027417805181325043140951688242244396301375282952069665961141545111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G033082F02AtanPositive.lo = N3.frac (506081684859291567869612206160350248811447292055151630342648232604528675899268314348511322204504463561172546112342140704844471978681968980889041366443371555752854732790093673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f572e7f482c65f4c
  have hBridge46 : q11EdgeS001G033082F02AtanPositive.hi = N3.frac (506081684859589578726008650032052045083868828655653190000055804788259714283798099354194277163195710700515266027417805181325043140951688242244396301375282952069665961141545111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d9f7eb1de1b69bbc
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (506081684859291567869612206160350248811447292055151630342648232604528675899268314348511322204504463561172546112342140704844471978681968980889041366443371555752854732790093673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (506081684859291567869612206160350248811447292055151630342648232604528675899268314348511322204504463561172546112342140704844471978681968980889041366443371555752854732790093673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G033082F02AtanShifted.hi) = q11EdgeS001G033082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (506081684859589578726008650032052045083868828655653190000055804788259714283798099354194277163195710700515266027417805181325043140951688242244396301375282952069665961141545111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (506081684859589578726008650032052045083868828655653190000055804788259714283798099354194277163195710700515266027417805181325043140951688242244396301375282952069665961141545111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G033082F02AtanShifted.lo) = q11EdgeS001G033082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G033082F02AtanValue_exact : atanI q11EdgeS001G033082F02AtanArgument = q11EdgeS001G033082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G033082F02AtanArgument q11EdgeS001G033082F02AtanMagnitude q11EdgeS001G033082F02AtanPositive q11EdgeS001G033082F02AtanValue
    q11EdgeS001G033082F02AtanMagnitude_exact q11EdgeS001G033082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082F02AtanArgument = N3.frac (24569417627367228400829) (646164594050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (646164594050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 646164594049999999999 rfl
  have hInt7 : (0 : Int) * 646164594050000000000 ≤ (24569417627367228400829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24569417627367228400829 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G033082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G033082F02AtanPositive.lo = N3.frac (506081684859291567869612206160350248811447292055151630342648232604528675899268314348511322204504463561172546112342140704844471978681968980889041366443371555752854732790093673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f572e7f482c65f4c
  have hBridge10 : q11EdgeS001G033082F02AtanPositive.hi = N3.frac (506081684859589578726008650032052045083868828655653190000055804788259714283798099354194277163195710700515266027417805181325043140951688242244396301375282952069665961141545111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d9f7eb1de1b69bbc
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1698198830765 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (506081684859291567869612206160350248811447292055151630342648232604528675899268314348511322204504463561172546112342140704844471978681968980889041366443371555752854732790093673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 327619215391465557339748562312702655443562418744997258127169626415414039411420045501557186194137002273844980538646181927061218007068328204244302672539580408901416527748661248 rfl
  have hInt13 : (506081684859291567869612206160350248811447292055151630342648232604528675899268314348511322204504463561172546112342140704844471978681968980889041366443371555752854732790093673 : Int) * 1099511627776 < ((1698198830765 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 47184458938243848571726339740019693323450063913527300107839531008953608687877442258150047686003856958776542522581180961429373174799640393882939156957191098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G033082F02AtanPositive.lo) = N3.frac (1698198830765) 1099511627776 := root129_rdn_cert (1698198830765 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1698198830767 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (506081684859589578726008650032052045083868828655653190000055804788259714283798099354194277163195710700515266027417805181325043140951688242244396301375282952069665961141545111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 327619217352435539104089996413592825163307826879059060702225119618072374345095339766045830734531460703137554197449085084421830434191876840826580152145207487319828135344603135 rfl
  have hInt17 : (506081684859589578726008650032052045083868828655653190000055804788259714283798099354194277163195710700515266027417805181325043140951688242244396301375282952069665961141545111 : Int) * 1099511627776 ≤ (1698198830767 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 47182497968262084230292238849849973578041929851724725052346328350618675012583177769505507291545427666202883719678023600816946051251003811605459551330112680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G033082F02AtanPositive.hi) = N3.frac (1698198830767) 1099511627776 := root129_rup_cert (1698198830767 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G033082F02AtanValue.lo = N3.frac (1698198830765) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G033082F02AtanValue.hi = N3.frac (1698198830767) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1698198830765 : Int) * 1099511627776 = (1698198830765 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G033082F02AtanPositive.lo) = q11EdgeS001G033082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1698198830767 : Int) * 1099511627776 = (1698198830767 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G033082F02AtanPositive.hi) = q11EdgeS001G033082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G033082F02 : EV := ⟨⟨((3392197419959 : Rat) / 1099511627776), ((1696098710039 : Rat) / 549755813888)⟩, ⟨((873688759435 : Rat) / 549755813888), ((873688759447 : Rat) / 549755813888)⟩, ⟨((1698198830765 : Rat) / 1099511627776), ((1698198830767 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G033082F02AtU_exact : edge q11EdgeS001G033082F02U q11EdgeS001G033082Y = q11EdgeS001G033082F02 := by
  refine q11Edge082_exact q11EdgeS001G033082F02U q11EdgeS001G033082Y q11EdgeS001G033082F02LogArgument q11EdgeS001G033082F02AtanArgument q11EdgeS001G033082F02LogValue q11EdgeS001G033082F02AtanValue q11EdgeS001G033082F02
    q11EdgeS001G033082F02LogArgument_exact q11EdgeS001G033082F02AtanArgument_exact q11EdgeS001G033082F02LogValue_exact q11EdgeS001G033082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082F02U = N3.frac (24569417627367228400829) (5015923749837104605000) := rfl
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
  have hInt18 : (0 : Int) * 5015923749837104605000 ≤ (24569417627367228400829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24569417627367228400829 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G033082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003184749967420921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003184749967420920 rfl
  have hInt22 : (0 : Int) * 1003184749967420921 ≤ (129232918810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129232918810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G033082F02LogValue.lo = N3.frac (873688759435) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G033082F02LogValue.hi = N3.frac (873688759447) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (873688759435 : Int) * (549755813888 : Int) = (873688759435 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F02LogValue.lo) = N3.frac (873688759435) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (873688759447 : Int) * (549755813888 : Int) = (873688759447 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F02LogValue.hi) = N3.frac (873688759447) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G033082F02AtanValue.lo = N3.frac (1698198830765) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G033082F02AtanValue.hi = N3.frac (1698198830767) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((873688759435 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (323932945547 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F02LogValue.lo) - (1 : Rat)) = N3.frac (323932945547) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2757533243491846349543167754240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24569417627367228400829 : Int) * (323932945547 : Int) * (2757533243491846349543167754240000 : Int) = (7958843822407450334538052346658463 : Int) * 5015923749837104605000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G033082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F02LogValue.lo) - (1 : Rat))) = N3.frac (7958843822407450334538052346658463) (2757533243491846349543167754240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003184749967420921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8617291385912019842322399232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (129232918810000000 : Int) * (1698198830765 : Int) * (8617291385912019842322399232 : Int) = (1714556184527266993669140625 : Int) * 1003184749967420921 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G033082Y * q11EdgeS001G033082F02AtanValue.lo) = N3.frac (1714556184527266993669140625) (8617291385912019842322399232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2757533243491846349543167754240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8617291385912019842322399232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2757533243491846349543167754240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((7958843822407450334538052346658463 : Int) * 8617291385912019842322399232 + (1714556184527266993669140625 : Int) * 2757533243491846349543167754240000) * (2757533243491846349543167754240000 : Int) = (8507501801456175772512177346658463 : Int) * 2757533243491846349543167754240000 * 8617291385912019842322399232 := rfl
  have hBridge57 : ((q11EdgeS001G033082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082F02AtanValue.lo)) = N3.frac (8507501801456175772512177346658463) (2757533243491846349543167754240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((873688759447 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (323932945559 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F02LogValue.hi) - (1 : Rat)) = N3.frac (323932945559) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2757533243491846349543167754240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (24569417627367228400829 : Int) * (323932945559 : Int) * (2757533243491846349543167754240000 : Int) = (7958843822702283346066459087468411 : Int) * 5015923749837104605000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G033082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F02LogValue.hi) - (1 : Rat))) = N3.frac (7958843822702283346066459087468411) (2757533243491846349543167754240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003184749967420921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8617291385912019842322399232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (129232918810000000 : Int) * (1698198830767 : Int) * (8617291385912019842322399232 : Int) = (1714556184529286258025546875 : Int) * 1003184749967420921 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G033082Y * q11EdgeS001G033082F02AtanValue.hi) = N3.frac (1714556184529286258025546875) (8617291385912019842322399232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2757533243491846349543167754240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8617291385912019842322399232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2757533243491846349543167754240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((7958843822702283346066459087468411 : Int) * 8617291385912019842322399232 + (1714556184529286258025546875 : Int) * 2757533243491846349543167754240000) * (2757533243491846349543167754240000 : Int) = (8507501801751654948634634087468411 : Int) * 2757533243491846349543167754240000 * 8617291385912019842322399232 := rfl
  have hBridge77 : ((q11EdgeS001G033082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082F02AtanValue.hi)) = N3.frac (8507501801751654948634634087468411) (2757533243491846349543167754240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2757533243491846349543167754240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3392197419959 : Int) * 2757533243491846349543167754240000 ≤ (8507501801456175772512177346658463 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2118075789252256977587104580108288 rfl
  have hInt80 : (8507501801456175772512177346658463 : Int) * 1099511627776 < ((3392197419959 : Int)+1) * 2757533243491846349543167754240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 639457454239589371956063174131711 rfl
  have hBridge81 : (rdn ((q11EdgeS001G033082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082F02AtanValue.lo))) = N3.frac (3392197419959) 1099511627776 := root129_rdn_cert (3392197419959 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2757533243491846349543167754240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3392197420078 : Int)-1) * 2757533243491846349543167754240000 < (8507501801751654948634634087468411 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1611942969528190727582963713703935 rfl
  have hInt84 : (8507501801751654948634634087468411 : Int) * 1099511627776 ≤ (3392197420078 : Int) * 2757533243491846349543167754240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1145590273963655621960204040536064 rfl
  have hBridge85 : (rup ((q11EdgeS001G033082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082F02AtanValue.hi))) = N3.frac (3392197420078) 1099511627776 := root129_rup_cert (3392197420078 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G033082F02.g.lo = N3.frac (3392197419959) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3392197419959 : Int) * 1099511627776 = (3392197419959 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G033082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082F02AtanValue.lo))) = q11EdgeS001G033082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G033082F02.g.hi = N3.frac (1696098710039) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3392197420078 : Int) * 549755813888 = (1696098710039 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G033082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082F02AtanValue.hi))) = q11EdgeS001G033082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G033082F02.l.lo = N3.frac (873688759435) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (873688759435 : Int) * 549755813888 = (873688759435 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F02LogValue.lo) = q11EdgeS001G033082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G033082F02.l.hi = N3.frac (873688759447) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (873688759447 : Int) * 549755813888 = (873688759447 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F02LogValue.hi) = q11EdgeS001G033082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G033082F02.a.lo = N3.frac (1698198830765) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1698198830765 : Int) * 1099511627776 = (1698198830765 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G033082F02AtanValue.lo = q11EdgeS001G033082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G033082F02.a.hi = N3.frac (1698198830767) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1698198830767 : Int) * 1099511627776 = (1698198830767 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G033082F02AtanValue.hi = q11EdgeS001G033082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G033082F02_exact : edge (q11EdgeS001G033082X + frequencyEdge 2) q11EdgeS001G033082Y = q11EdgeS001G033082F02 := by
  rw [q11EdgeS001G033082F02U_exact]
  exact q11EdgeS001G033082F02AtU_exact

end Li2Lean.P0.Q11Data
end
