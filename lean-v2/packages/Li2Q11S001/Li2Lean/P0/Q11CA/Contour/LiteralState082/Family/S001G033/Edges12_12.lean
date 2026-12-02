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
def q11EdgeS001G033082F03U : Rat := ((29585341377204333005829 : Rat) / 5015923749837104605000)
def q11EdgeS001G033082F03LogArgument : Rat := ((875709953088322580888523243750337114147977241 : Rat) / 25159491064179920738934272409712206025000000)
def q11EdgeS001G033082F03AtanArgument : Rat := ((29585341377204333005829 : Rat) / 646164594050000000000)
theorem q11EdgeS001G033082F03U_exact : q11EdgeS001G033082X + frequencyEdge 3 = q11EdgeS001G033082F03U := by
  have hBridge1 : q11EdgeS001G033082X = N3.frac (12029608252774466888329) (5015923749837104605000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029608252774466888329 : Int) * 2 + (7 : Int) * 5015923749837104605000) * (5015923749837104605000 : Int) = (29585341377204333005829 : Int) * 5015923749837104605000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G033082X + frequencyEdge 3) = N3.frac (29585341377204333005829) (5015923749837104605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G033082F03U = N3.frac (29585341377204333005829) (5015923749837104605000) := rfl
  have hInt9 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29585341377204333005829 : Int) * 5015923749837104605000 = (29585341377204333005829 : Int) * 5015923749837104605000 := rfl
  have hBridge12 : (q11EdgeS001G033082X + frequencyEdge 3) = q11EdgeS001G033082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G033082F03LogArgument_exact : q11EdgeS001G033082F03U ^ 2 + q11EdgeS001G033082Y ^ 2 = q11EdgeS001G033082F03LogArgument := by
  have hBridge1 : q11EdgeS001G033082F03U = N3.frac (29585341377204333005829) (5015923749837104605000) := rfl
  have hInt2 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29585341377204333005829 : Int) * (29585341377204333005829 : Int) * (25159491064179920738934272409712206025000000 : Int) = (875292424405718779593120743750337114147977241 : Int) * 5015923749837104605000 * 5015923749837104605000 := rfl
  have hBridge6 : (q11EdgeS001G033082F03U * q11EdgeS001G033082F03U) = N3.frac (875292424405718779593120743750337114147977241) (25159491064179920738934272409712206025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F03U ^ 2) = (q11EdgeS001G033082F03U * q11EdgeS001G033082F03U) := pow_two q11EdgeS001G033082F03U
  have hBridge8 : (q11EdgeS001G033082F03U ^ 2) = N3.frac (875292424405718779593120743750337114147977241) (25159491064179920738934272409712206025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((875292424405718779593120743750337114147977241 : Int) * 1006379642567196829557370896388488241 + (16701147304152051816100000000000000 : Int) * 25159491064179920738934272409712206025000000) * (25159491064179920738934272409712206025000000 : Int) = (875709953088322580888523243750337114147977241 : Int) * 25159491064179920738934272409712206025000000 * 1006379642567196829557370896388488241 := rfl
  have hBridge21 : ((q11EdgeS001G033082F03U ^ 2) + (q11EdgeS001G033082Y ^ 2)) = N3.frac (875709953088322580888523243750337114147977241) (25159491064179920738934272409712206025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G033082F03LogArgument = N3.frac (875709953088322580888523243750337114147977241) (25159491064179920738934272409712206025000000) := rfl
  have hInt23 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (875709953088322580888523243750337114147977241 : Int) * 25159491064179920738934272409712206025000000 = (875709953088322580888523243750337114147977241 : Int) * 25159491064179920738934272409712206025000000 := rfl
  have hBridge26 : ((q11EdgeS001G033082F03U ^ 2) + (q11EdgeS001G033082Y ^ 2)) = q11EdgeS001G033082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G033082F03AtanArgument_exact : q11EdgeS001G033082F03U / q11EdgeS001G033082Y = q11EdgeS001G033082F03AtanArgument := by
  have hBridge1 : q11EdgeS001G033082F03U = N3.frac (29585341377204333005829) (5015923749837104605000) := rfl
  have hBridge2 : q11EdgeS001G033082Y = N3.frac (129232918810000000) (1003184749967420921) := rfl
  have hInt3 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003184749967420921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (129232918810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29585341377204333005829 : Int) * 1003184749967420921 * (646164594050000000000 : Int) = (29585341377204333005829 : Int) * 5015923749837104605000 * (129232918810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G033082F03U / q11EdgeS001G033082Y) = N3.frac (29585341377204333005829) (646164594050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G033082F03AtanArgument = N3.frac (29585341377204333005829) (646164594050000000000) := rfl
  have hInt10 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29585341377204333005829 : Int) * 646164594050000000000 = (29585341377204333005829 : Int) * 646164594050000000000 := rfl
  have hBridge13 : (q11EdgeS001G033082F03U / q11EdgeS001G033082Y) = q11EdgeS001G033082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G033082F03LogK : Int := 5
def q11EdgeS001G033082F03LogDown : Rat := ((597968472367 : Rat) / 549755813888)
def q11EdgeS001G033082F03LogUp : Rat := ((1195936944735 : Rat) / 1099511627776)
def q11EdgeS001G033082F03LogY : Rat := ((48212658479 : Rat) / 1147724286255)
theorem q11EdgeS001G033082F03LogK_exact : logRed q11EdgeS001G033082F03LogArgument = q11EdgeS001G033082F03LogK := by
  have hBridge1 : q11EdgeS001G033082F03LogArgument = N3.frac (875709953088322580888523243750337114147977241) (25159491064179920738934272409712206025000000) := rfl
  have hInt2 : (25159491064179920738934272409712206025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2126617706645375811839231657134433326023639 : Int) * 875709953088322580888523243750337114147977241 + (74019791869900461378356157093670063380528544 : Int) * 25159491064179920738934272409712206025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G033082F03LogArgument.num = (875709953088322580888523243750337114147977241 : Int) ∧ q11EdgeS001G033082F03LogArgument.den = (25159491064179920738934272409712206025000000 : Nat) := N3.canonical hInt2 (-2126617706645375811839231657134433326023639) (74019791869900461378356157093670063380528544) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 875709953088322580888523243750337114147977241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (875709953088322580888523243750337114147977241 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 875709953088322580888523243750337114147977241 = 149 := N3.log2 hInt5 hInt6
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
  have hInt21 : (875709953088322580888523243750337114147977241 : Int) * 1 * (805103714053757463645896717110790592800000000 : Int) = (875709953088322580888523243750337114147977241 : Int) * 25159491064179920738934272409712206025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G033082F03LogArgument / pow2z (5 : Int)) = N3.frac (875709953088322580888523243750337114147977241) (805103714053757463645896717110790592800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (805103714053757463645896717110790592800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 805103714053757463645896717110790592799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (875709953088322580888523243750337114147977241 : Int) * 3 ≤ (4 : Int) * 805103714053757463645896717110790592800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 593284996950062111918017137192151028756068277 rfl
  have hBridge42 : (q11EdgeS001G033082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (805103714053757463645896717110790592800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 805103714053757463645896717110790592799999999 rfl
  have hInt45 : (2 : Int) * 805103714053757463645896717110790592800000000 ≤ (875709953088322580888523243750337114147977241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1016922431157452815373776297029430156843931723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G033082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G033082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G033082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 875709953088322580888523243750337114147977241 : Int) - (Nat.log2 25159491064179920738934272409712206025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G033082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS001G033082F03LogDown_exact : rdn (q11EdgeS001G033082F03LogArgument / pow2z q11EdgeS001G033082F03LogK) = q11EdgeS001G033082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G033082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G033082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G033082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082F03LogArgument = N3.frac (875709953088322580888523243750337114147977241) (25159491064179920738934272409712206025000000) := rfl
  have hInt10 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (805103714053757463645896717110790592800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (875709953088322580888523243750337114147977241 : Int) * 1 * (805103714053757463645896717110790592800000000 : Int) = (875709953088322580888523243750337114147977241 : Int) * 25159491064179920738934272409712206025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082F03LogArgument / pow2z q11EdgeS001G033082F03LogK) = N3.frac (875709953088322580888523243750337114147977241) (805103714053757463645896717110790592800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (805103714053757463645896717110790592800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1195936944734 : Int) * 805103714053757463645896717110790592800000000 ≤ (875709953088322580888523243750337114147977241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 339480304794823815545177989088077274511446016 rfl
  have hInt18 : (875709953088322580888523243750337114147977241 : Int) * 1099511627776 < ((1195936944734 : Int)+1) * 805103714053757463645896717110790592800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 465623409258933648100718728022713318288553983 rfl
  have hBridge19 : (rdn (q11EdgeS001G033082F03LogArgument / pow2z q11EdgeS001G033082F03LogK)) = N3.frac (1195936944734) 1099511627776 := root129_rdn_cert (1195936944734 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G033082F03LogDown = N3.frac (597968472367) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1195936944734 : Int) * 549755813888 = (597968472367 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G033082F03LogArgument / pow2z q11EdgeS001G033082F03LogK)) = q11EdgeS001G033082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G033082F03LogUp_exact : rup (q11EdgeS001G033082F03LogArgument / pow2z q11EdgeS001G033082F03LogK) = q11EdgeS001G033082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G033082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G033082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G033082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082F03LogArgument = N3.frac (875709953088322580888523243750337114147977241) (25159491064179920738934272409712206025000000) := rfl
  have hInt10 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (805103714053757463645896717110790592800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (875709953088322580888523243750337114147977241 : Int) * 1 * (805103714053757463645896717110790592800000000 : Int) = (875709953088322580888523243750337114147977241 : Int) * 25159491064179920738934272409712206025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082F03LogArgument / pow2z q11EdgeS001G033082F03LogK) = N3.frac (875709953088322580888523243750337114147977241) (805103714053757463645896717110790592800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (805103714053757463645896717110790592800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1195936944735 : Int)-1) * 805103714053757463645896717110790592800000000 < (875709953088322580888523243750337114147977241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 339480304794823815545177989088077274511446015 rfl
  have hInt18 : (875709953088322580888523243750337114147977241 : Int) * 1099511627776 ≤ (1195936944735 : Int) * 805103714053757463645896717110790592800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 465623409258933648100718728022713318288553984 rfl
  have hBridge19 : (rup (q11EdgeS001G033082F03LogArgument / pow2z q11EdgeS001G033082F03LogK)) = N3.frac (1195936944735) 1099511627776 := root129_rup_cert (1195936944735 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G033082F03LogUp = N3.frac (1195936944735) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1195936944735 : Int) * 1099511627776 = (1195936944735 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G033082F03LogArgument / pow2z q11EdgeS001G033082F03LogK)) = q11EdgeS001G033082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G033082F03LogY_exact : logCoordinate q11EdgeS001G033082F03LogDown = q11EdgeS001G033082F03LogY := by
  have hBridge1 : q11EdgeS001G033082F03LogDown = N3.frac (597968472367) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((597968472367 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (48212658479 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G033082F03LogDown - (1 : Rat)) = N3.frac (48212658479) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((597968472367 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1147724286255 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G033082F03LogDown + (1 : Rat)) = N3.frac (1147724286255) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1147724286255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1147724286255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (48212658479 : Int) * 549755813888 * (1147724286255 : Int) = (48212658479 : Int) * 549755813888 * (1147724286255 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G033082F03LogDown - (1 : Rat)) / (q11EdgeS001G033082F03LogDown + (1 : Rat))) = N3.frac (48212658479) (1147724286255) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G033082F03LogDown = ((q11EdgeS001G033082F03LogDown - (1 : Rat)) / (q11EdgeS001G033082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G033082F03LogDown = N3.frac (48212658479) (1147724286255) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G033082F03LogY = N3.frac (48212658479) (1147724286255) := rfl
  have hInt23 : (1147724286255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1147724286255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48212658479 : Int) * 1147724286255 = (48212658479 : Int) * 1147724286255 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G033082F03LogDown = q11EdgeS001G033082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G033082F03LogH0 : Rat := ((305578003298616861366722511069244638845034370928523284736802942958407737419903625843957456623152532347588909246406168200732 : Rat) / 305398177352986157230167339328328007752468145983811906611274828907299607284043604287368873508161145991332116519971455078125)
def q11EdgeS001G033082F03LogH1 : Rat := ((77362446235218454467189664529813556702815918229389480167077621264517503274999249501312189378251727 : Rat) / 231841563895868052084695136649318660697775050688107939908333049003131997220357961396374732842578125)
def q11EdgeS001G033082F03LogH2 : Rat := ((35244711103756392303843374577110143577004088657020600464243680477594600672 : Rat) / 176001413025971684911611509922669299584554232995617043720088403749798078125)
def q11EdgeS001G033082F03LogH3 : Rat := ((19113467298968134641971821521497100317752693144567 : Rat) / 133610629891419342902326582945664578760683536298125)
def q11EdgeS001G033082F03LogH4 : Rat := ((1612322394865950579612916 : Rat) / 14489981409855041001175275)
def q11EdgeS001G033082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G033082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G033082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G033082F03LogP1 : Rat := ((2324460437612690593441 : Rat) / 1317271037259549181925025)
def q11EdgeS001G033082F03LogP2 : Rat := ((5403116326026581058526702150725084752220481 : Rat) / 1735202985602848609121124453839799724164721250625)
def q11EdgeS001G033082F03LogP3 : Rat := ((12559330139668019629142882239732285463880859190893183946364465121 : Rat) / 2285732636700930972878071557437263630968236792150870697663485762984390625)
def q11EdgeS001G033082F03LogP4 : Rat := ((29193666032574979378576678347716436290024002880631418364877033131370936326460035871361 : Rat) / 3010929401245039637463573203237904684386688969975427791017312324715999963900752745407464062890625)
def q11EdgeS001G033082F03LogP5 : Rat := ((67859521721597977367809062342929867909576811174126240281420251086576020362753547136338089733551318626343201 : Rat) / 3966210095493326717274900510757506594187897999789765020925647128666228666026540315420374980625469428458858656103525390625)
def q11EdgeS001G033082F03LogP6 : Rat := ((157736773557173517444921857526515226158314657607038322143164925964025753610676495684648105529586661990577823686041129756425544641 : Rat) / 5224573686479790097072582243895203892931037942120320374346685923693462424397975438636493676579407474843761878112026985111010222836587402587890625)
theorem q11EdgeS001G033082F03LogH6_exact : hsum (q11EdgeS001G033082F03LogY ^ 2) 6 0 = q11EdgeS001G033082F03LogH6 := by
  have hBridge1 : q11EdgeS001G033082F03LogY = N3.frac (48212658479) (1147724286255) := rfl
  have hInt2 : (1147724286255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1147724286255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1317271037259549181925025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48212658479 : Int) * (48212658479 : Int) * (1317271037259549181925025 : Int) = (2324460437612690593441 : Int) * 1147724286255 * 1147724286255 := rfl
  have hBridge6 : (q11EdgeS001G033082F03LogY * q11EdgeS001G033082F03LogY) = N3.frac (2324460437612690593441) (1317271037259549181925025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F03LogY ^ 2) = (q11EdgeS001G033082F03LogY * q11EdgeS001G033082F03LogY) := pow_two q11EdgeS001G033082F03LogY
  have hBridge8 : (q11EdgeS001G033082F03LogY ^ 2) = N3.frac (2324460437612690593441) (1317271037259549181925025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G033082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G033082F03LogH5_exact : hsum (q11EdgeS001G033082F03LogY ^ 2) 5 1 = q11EdgeS001G033082F03LogH5 := by
  have hBridge1 : q11EdgeS001G033082F03LogY = N3.frac (48212658479) (1147724286255) := rfl
  have hInt2 : (1147724286255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1147724286255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1317271037259549181925025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48212658479 : Int) * (48212658479 : Int) * (1317271037259549181925025 : Int) = (2324460437612690593441 : Int) * 1147724286255 * 1147724286255 := rfl
  have hBridge6 : (q11EdgeS001G033082F03LogY * q11EdgeS001G033082F03LogY) = N3.frac (2324460437612690593441) (1317271037259549181925025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F03LogY ^ 2) = (q11EdgeS001G033082F03LogY * q11EdgeS001G033082F03LogY) := pow_two q11EdgeS001G033082F03LogY
  have hBridge8 : (q11EdgeS001G033082F03LogY ^ 2) = N3.frac (2324460437612690593441) (1317271037259549181925025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1317271037259549181925025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2324460437612690593441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1317271037259549181925025 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G033082F03LogY ^ 2) * q11EdgeS001G033082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G033082F03LogY ^ 2) * q11EdgeS001G033082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G033082F03LogY ^ 2) * q11EdgeS001G033082F03LogH6)) = q11EdgeS001G033082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082F03LogY ^ 2) 5 0 q11EdgeS001G033082F03LogH6 q11EdgeS001G033082F03LogH5 q11EdgeS001G033082F03LogH6_exact hBridge32
theorem q11EdgeS001G033082F03LogH4_exact : hsum (q11EdgeS001G033082F03LogY ^ 2) 4 2 = q11EdgeS001G033082F03LogH4 := by
  have hBridge1 : q11EdgeS001G033082F03LogY = N3.frac (48212658479) (1147724286255) := rfl
  have hInt2 : (1147724286255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1147724286255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1317271037259549181925025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48212658479 : Int) * (48212658479 : Int) * (1317271037259549181925025 : Int) = (2324460437612690593441 : Int) * 1147724286255 * 1147724286255 := rfl
  have hBridge6 : (q11EdgeS001G033082F03LogY * q11EdgeS001G033082F03LogY) = N3.frac (2324460437612690593441) (1317271037259549181925025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F03LogY ^ 2) = (q11EdgeS001G033082F03LogY * q11EdgeS001G033082F03LogY) := pow_two q11EdgeS001G033082F03LogY
  have hBridge8 : (q11EdgeS001G033082F03LogY ^ 2) = N3.frac (2324460437612690593441) (1317271037259549181925025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082F03LogH4 = N3.frac (1612322394865950579612916) (14489981409855041001175275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1317271037259549181925025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14489981409855041001175275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2324460437612690593441 : Int) * (1 : Int) * (14489981409855041001175275 : Int) = (2324460437612690593441 : Int) * 1317271037259549181925025 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G033082F03LogY ^ 2) * q11EdgeS001G033082F03LogH5) = N3.frac (2324460437612690593441) (14489981409855041001175275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14489981409855041001175275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14489981409855041001175275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14489981409855041001175275 + (2324460437612690593441 : Int) * 9) * (14489981409855041001175275 : Int) = (1612322394865950579612916 : Int) * 9 * 14489981409855041001175275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G033082F03LogY ^ 2) * q11EdgeS001G033082F03LogH5)) = N3.frac (1612322394865950579612916) (14489981409855041001175275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14489981409855041001175275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14489981409855041001175275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1612322394865950579612916 : Int) * 14489981409855041001175275 = (1612322394865950579612916 : Int) * 14489981409855041001175275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G033082F03LogY ^ 2) * q11EdgeS001G033082F03LogH5)) = q11EdgeS001G033082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082F03LogY ^ 2) 4 1 q11EdgeS001G033082F03LogH5 q11EdgeS001G033082F03LogH4 q11EdgeS001G033082F03LogH5_exact hBridge32
theorem q11EdgeS001G033082F03LogH3_exact : hsum (q11EdgeS001G033082F03LogY ^ 2) 3 3 = q11EdgeS001G033082F03LogH3 := by
  have hBridge1 : q11EdgeS001G033082F03LogY = N3.frac (48212658479) (1147724286255) := rfl
  have hInt2 : (1147724286255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1147724286255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1317271037259549181925025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48212658479 : Int) * (48212658479 : Int) * (1317271037259549181925025 : Int) = (2324460437612690593441 : Int) * 1147724286255 * 1147724286255 := rfl
  have hBridge6 : (q11EdgeS001G033082F03LogY * q11EdgeS001G033082F03LogY) = N3.frac (2324460437612690593441) (1317271037259549181925025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F03LogY ^ 2) = (q11EdgeS001G033082F03LogY * q11EdgeS001G033082F03LogY) := pow_two q11EdgeS001G033082F03LogY
  have hBridge8 : (q11EdgeS001G033082F03LogY ^ 2) = N3.frac (2324460437612690593441) (1317271037259549181925025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082F03LogH3 = N3.frac (19113467298968134641971821521497100317752693144567) (133610629891419342902326582945664578760683536298125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082F03LogH4 = N3.frac (1612322394865950579612916) (14489981409855041001175275) := rfl
  have hInt19 : (1317271037259549181925025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14489981409855041001175275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19087232841631334700332368992237796965811933756875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2324460437612690593441 : Int) * (1612322394865950579612916 : Int) * (19087232841631334700332368992237796965811933756875 : Int) = (3747779619542848805636075608471907420108483956 : Int) * 1317271037259549181925025 * 14489981409855041001175275 := rfl
  have hBridge23 : ((q11EdgeS001G033082F03LogY ^ 2) * q11EdgeS001G033082F03LogH4) = N3.frac (3747779619542848805636075608471907420108483956) (19087232841631334700332368992237796965811933756875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19087232841631334700332368992237796965811933756875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (133610629891419342902326582945664578760683536298125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19087232841631334700332368992237796965811933756875 + (3747779619542848805636075608471907420108483956 : Int) * 7) * (133610629891419342902326582945664578760683536298125 : Int) = (19113467298968134641971821521497100317752693144567 : Int) * 7 * 19087232841631334700332368992237796965811933756875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G033082F03LogY ^ 2) * q11EdgeS001G033082F03LogH4)) = N3.frac (19113467298968134641971821521497100317752693144567) (133610629891419342902326582945664578760683536298125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (133610629891419342902326582945664578760683536298125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (133610629891419342902326582945664578760683536298125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19113467298968134641971821521497100317752693144567 : Int) * 133610629891419342902326582945664578760683536298125 = (19113467298968134641971821521497100317752693144567 : Int) * 133610629891419342902326582945664578760683536298125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G033082F03LogY ^ 2) * q11EdgeS001G033082F03LogH4)) = q11EdgeS001G033082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082F03LogY ^ 2) 3 2 q11EdgeS001G033082F03LogH4 q11EdgeS001G033082F03LogH3 q11EdgeS001G033082F03LogH4_exact hBridge32
theorem q11EdgeS001G033082F03LogH2_exact : hsum (q11EdgeS001G033082F03LogY ^ 2) 2 4 = q11EdgeS001G033082F03LogH2 := by
  have hBridge1 : q11EdgeS001G033082F03LogY = N3.frac (48212658479) (1147724286255) := rfl
  have hInt2 : (1147724286255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1147724286255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1317271037259549181925025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48212658479 : Int) * (48212658479 : Int) * (1317271037259549181925025 : Int) = (2324460437612690593441 : Int) * 1147724286255 * 1147724286255 := rfl
  have hBridge6 : (q11EdgeS001G033082F03LogY * q11EdgeS001G033082F03LogY) = N3.frac (2324460437612690593441) (1317271037259549181925025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F03LogY ^ 2) = (q11EdgeS001G033082F03LogY * q11EdgeS001G033082F03LogY) := pow_two q11EdgeS001G033082F03LogY
  have hBridge8 : (q11EdgeS001G033082F03LogY ^ 2) = N3.frac (2324460437612690593441) (1317271037259549181925025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082F03LogH2 = N3.frac (35244711103756392303843374577110143577004088657020600464243680477594600672) (176001413025971684911611509922669299584554232995617043720088403749798078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082F03LogH3 = N3.frac (19113467298968134641971821521497100317752693144567) (133610629891419342902326582945664578760683536298125) := rfl
  have hInt19 : (1317271037259549181925025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (133610629891419342902326582945664578760683536298125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (176001413025971684911611509922669299584554232995617043720088403749798078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2324460437612690593441 : Int) * (19113467298968134641971821521497100317752693144567 : Int) * (176001413025971684911611509922669299584554232995617043720088403749798078125 : Int) = (44428498562055321521072592576283660093242057897191720225999727634985047 : Int) * 1317271037259549181925025 * 133610629891419342902326582945664578760683536298125 := rfl
  have hBridge23 : ((q11EdgeS001G033082F03LogY ^ 2) * q11EdgeS001G033082F03LogH3) = N3.frac (44428498562055321521072592576283660093242057897191720225999727634985047) (176001413025971684911611509922669299584554232995617043720088403749798078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (176001413025971684911611509922669299584554232995617043720088403749798078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (176001413025971684911611509922669299584554232995617043720088403749798078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 176001413025971684911611509922669299584554232995617043720088403749798078125 + (44428498562055321521072592576283660093242057897191720225999727634985047 : Int) * 5) * (176001413025971684911611509922669299584554232995617043720088403749798078125 : Int) = (35244711103756392303843374577110143577004088657020600464243680477594600672 : Int) * 5 * 176001413025971684911611509922669299584554232995617043720088403749798078125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G033082F03LogY ^ 2) * q11EdgeS001G033082F03LogH3)) = N3.frac (35244711103756392303843374577110143577004088657020600464243680477594600672) (176001413025971684911611509922669299584554232995617043720088403749798078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (176001413025971684911611509922669299584554232995617043720088403749798078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (176001413025971684911611509922669299584554232995617043720088403749798078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35244711103756392303843374577110143577004088657020600464243680477594600672 : Int) * 176001413025971684911611509922669299584554232995617043720088403749798078125 = (35244711103756392303843374577110143577004088657020600464243680477594600672 : Int) * 176001413025971684911611509922669299584554232995617043720088403749798078125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G033082F03LogY ^ 2) * q11EdgeS001G033082F03LogH3)) = q11EdgeS001G033082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082F03LogY ^ 2) 2 3 q11EdgeS001G033082F03LogH3 q11EdgeS001G033082F03LogH2 q11EdgeS001G033082F03LogH3_exact hBridge32
theorem q11EdgeS001G033082F03LogH1_exact : hsum (q11EdgeS001G033082F03LogY ^ 2) 1 5 = q11EdgeS001G033082F03LogH1 := by
  have hBridge1 : q11EdgeS001G033082F03LogY = N3.frac (48212658479) (1147724286255) := rfl
  have hInt2 : (1147724286255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1147724286255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1317271037259549181925025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48212658479 : Int) * (48212658479 : Int) * (1317271037259549181925025 : Int) = (2324460437612690593441 : Int) * 1147724286255 * 1147724286255 := rfl
  have hBridge6 : (q11EdgeS001G033082F03LogY * q11EdgeS001G033082F03LogY) = N3.frac (2324460437612690593441) (1317271037259549181925025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F03LogY ^ 2) = (q11EdgeS001G033082F03LogY * q11EdgeS001G033082F03LogY) := pow_two q11EdgeS001G033082F03LogY
  have hBridge8 : (q11EdgeS001G033082F03LogY ^ 2) = N3.frac (2324460437612690593441) (1317271037259549181925025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082F03LogH1 = N3.frac (77362446235218454467189664529813556702815918229389480167077621264517503274999249501312189378251727) (231841563895868052084695136649318660697775050688107939908333049003131997220357961396374732842578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082F03LogH2 = N3.frac (35244711103756392303843374577110143577004088657020600464243680477594600672) (176001413025971684911611509922669299584554232995617043720088403749798078125) := rfl
  have hInt19 : (1317271037259549181925025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (176001413025971684911611509922669299584554232995617043720088403749798078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (231841563895868052084695136649318660697775050688107939908333049003131997220357961396374732842578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2324460437612690593441 : Int) * (35244711103756392303843374577110143577004088657020600464243680477594600672 : Int) * (231841563895868052084695136649318660697775050688107939908333049003131997220357961396374732842578125 : Int) = (81924936595770438957952313374003136890901333353500197633271596806837534879929035853945097392352 : Int) * 1317271037259549181925025 * 176001413025971684911611509922669299584554232995617043720088403749798078125 := rfl
  have hBridge23 : ((q11EdgeS001G033082F03LogY ^ 2) * q11EdgeS001G033082F03LogH2) = N3.frac (81924936595770438957952313374003136890901333353500197633271596806837534879929035853945097392352) (231841563895868052084695136649318660697775050688107939908333049003131997220357961396374732842578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (231841563895868052084695136649318660697775050688107939908333049003131997220357961396374732842578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (231841563895868052084695136649318660697775050688107939908333049003131997220357961396374732842578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 231841563895868052084695136649318660697775050688107939908333049003131997220357961396374732842578125 + (81924936595770438957952313374003136890901333353500197633271596806837534879929035853945097392352 : Int) * 3) * (231841563895868052084695136649318660697775050688107939908333049003131997220357961396374732842578125 : Int) = (77362446235218454467189664529813556702815918229389480167077621264517503274999249501312189378251727 : Int) * 3 * 231841563895868052084695136649318660697775050688107939908333049003131997220357961396374732842578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G033082F03LogY ^ 2) * q11EdgeS001G033082F03LogH2)) = N3.frac (77362446235218454467189664529813556702815918229389480167077621264517503274999249501312189378251727) (231841563895868052084695136649318660697775050688107939908333049003131997220357961396374732842578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (231841563895868052084695136649318660697775050688107939908333049003131997220357961396374732842578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (231841563895868052084695136649318660697775050688107939908333049003131997220357961396374732842578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (77362446235218454467189664529813556702815918229389480167077621264517503274999249501312189378251727 : Int) * 231841563895868052084695136649318660697775050688107939908333049003131997220357961396374732842578125 = (77362446235218454467189664529813556702815918229389480167077621264517503274999249501312189378251727 : Int) * 231841563895868052084695136649318660697775050688107939908333049003131997220357961396374732842578125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G033082F03LogY ^ 2) * q11EdgeS001G033082F03LogH2)) = q11EdgeS001G033082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082F03LogY ^ 2) 1 4 q11EdgeS001G033082F03LogH2 q11EdgeS001G033082F03LogH1 q11EdgeS001G033082F03LogH2_exact hBridge32
theorem q11EdgeS001G033082F03LogH0_exact : hsum (q11EdgeS001G033082F03LogY ^ 2) 0 6 = q11EdgeS001G033082F03LogH0 := by
  have hBridge1 : q11EdgeS001G033082F03LogY = N3.frac (48212658479) (1147724286255) := rfl
  have hInt2 : (1147724286255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1147724286255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1317271037259549181925025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48212658479 : Int) * (48212658479 : Int) * (1317271037259549181925025 : Int) = (2324460437612690593441 : Int) * 1147724286255 * 1147724286255 := rfl
  have hBridge6 : (q11EdgeS001G033082F03LogY * q11EdgeS001G033082F03LogY) = N3.frac (2324460437612690593441) (1317271037259549181925025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F03LogY ^ 2) = (q11EdgeS001G033082F03LogY * q11EdgeS001G033082F03LogY) := pow_two q11EdgeS001G033082F03LogY
  have hBridge8 : (q11EdgeS001G033082F03LogY ^ 2) = N3.frac (2324460437612690593441) (1317271037259549181925025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082F03LogH0 = N3.frac (305578003298616861366722511069244638845034370928523284736802942958407737419903625843957456623152532347588909246406168200732) (305398177352986157230167339328328007752468145983811906611274828907299607284043604287368873508161145991332116519971455078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082F03LogH1 = N3.frac (77362446235218454467189664529813556702815918229389480167077621264517503274999249501312189378251727) (231841563895868052084695136649318660697775050688107939908333049003131997220357961396374732842578125) := rfl
  have hInt19 : (1317271037259549181925025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (231841563895868052084695136649318660697775050688107939908333049003131997220357961396374732842578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (305398177352986157230167339328328007752468145983811906611274828907299607284043604287368873508161145991332116519971455078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2324460437612690593441 : Int) * (77362446235218454467189664529813556702815918229389480167077621264517503274999249501312189378251727 : Int) * (305398177352986157230167339328328007752468145983811906611274828907299607284043604287368873508161145991332116519971455078125 : Int) = (179825945630704136555171740916631092566224944711378125528114051108130135860021556588583114991386356256792726434713122607 : Int) * 1317271037259549181925025 * 231841563895868052084695136649318660697775050688107939908333049003131997220357961396374732842578125 := rfl
  have hBridge23 : ((q11EdgeS001G033082F03LogY ^ 2) * q11EdgeS001G033082F03LogH1) = N3.frac (179825945630704136555171740916631092566224944711378125528114051108130135860021556588583114991386356256792726434713122607) (305398177352986157230167339328328007752468145983811906611274828907299607284043604287368873508161145991332116519971455078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (305398177352986157230167339328328007752468145983811906611274828907299607284043604287368873508161145991332116519971455078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (305398177352986157230167339328328007752468145983811906611274828907299607284043604287368873508161145991332116519971455078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 305398177352986157230167339328328007752468145983811906611274828907299607284043604287368873508161145991332116519971455078125 + (179825945630704136555171740916631092566224944711378125528114051108130135860021556588583114991386356256792726434713122607 : Int) * 1) * (305398177352986157230167339328328007752468145983811906611274828907299607284043604287368873508161145991332116519971455078125 : Int) = (305578003298616861366722511069244638845034370928523284736802942958407737419903625843957456623152532347588909246406168200732 : Int) * 1 * 305398177352986157230167339328328007752468145983811906611274828907299607284043604287368873508161145991332116519971455078125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G033082F03LogY ^ 2) * q11EdgeS001G033082F03LogH1)) = N3.frac (305578003298616861366722511069244638845034370928523284736802942958407737419903625843957456623152532347588909246406168200732) (305398177352986157230167339328328007752468145983811906611274828907299607284043604287368873508161145991332116519971455078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (305398177352986157230167339328328007752468145983811906611274828907299607284043604287368873508161145991332116519971455078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (305398177352986157230167339328328007752468145983811906611274828907299607284043604287368873508161145991332116519971455078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (305578003298616861366722511069244638845034370928523284736802942958407737419903625843957456623152532347588909246406168200732 : Int) * 305398177352986157230167339328328007752468145983811906611274828907299607284043604287368873508161145991332116519971455078125 = (305578003298616861366722511069244638845034370928523284736802942958407737419903625843957456623152532347588909246406168200732 : Int) * 305398177352986157230167339328328007752468145983811906611274828907299607284043604287368873508161145991332116519971455078125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G033082F03LogY ^ 2) * q11EdgeS001G033082F03LogH1)) = q11EdgeS001G033082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082F03LogY ^ 2) 0 5 q11EdgeS001G033082F03LogH1 q11EdgeS001G033082F03LogH0 q11EdgeS001G033082F03LogH1_exact hBridge32
theorem q11EdgeS001G033082F03LogP0_exact : (q11EdgeS001G033082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G033082F03LogP0 := by
  have hBridge1 : q11EdgeS001G033082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G033082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G033082F03LogP1_exact : (q11EdgeS001G033082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G033082F03LogP1 := by
  have hBridge1 : q11EdgeS001G033082F03LogP1 = N3.frac (2324460437612690593441) (1317271037259549181925025) := rfl
  have hBridge2 : q11EdgeS001G033082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G033082F03LogY = N3.frac (48212658479) (1147724286255) := rfl
  have hInt4 : (1147724286255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1147724286255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1317271037259549181925025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (48212658479 : Int) * (48212658479 : Int) * (1317271037259549181925025 : Int) = (2324460437612690593441 : Int) * 1147724286255 * 1147724286255 := rfl
  have hBridge8 : (q11EdgeS001G033082F03LogY * q11EdgeS001G033082F03LogY) = N3.frac (2324460437612690593441) (1317271037259549181925025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082F03LogY ^ 2) = (q11EdgeS001G033082F03LogY * q11EdgeS001G033082F03LogY) := pow_two q11EdgeS001G033082F03LogY
  have hBridge10 : (q11EdgeS001G033082F03LogY ^ 2) = N3.frac (2324460437612690593441) (1317271037259549181925025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1317271037259549181925025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1317271037259549181925025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2324460437612690593441 : Int) * (1317271037259549181925025 : Int) = (2324460437612690593441 : Int) * 1 * 1317271037259549181925025 := rfl
  have hBridge15 : (q11EdgeS001G033082F03LogP0 * (q11EdgeS001G033082F03LogY ^ 2)) = N3.frac (2324460437612690593441) (1317271037259549181925025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1317271037259549181925025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1317271037259549181925025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2324460437612690593441 : Int) * 1317271037259549181925025 = (2324460437612690593441 : Int) * 1317271037259549181925025 := rfl
  have hBridge19 : (q11EdgeS001G033082F03LogP0 * (q11EdgeS001G033082F03LogY ^ 2)) = q11EdgeS001G033082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082F03LogY ^ 2) 0 q11EdgeS001G033082F03LogP0 q11EdgeS001G033082F03LogP1 q11EdgeS001G033082F03LogP0_exact hBridge19
theorem q11EdgeS001G033082F03LogP2_exact : (q11EdgeS001G033082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G033082F03LogP2 := by
  have hBridge1 : q11EdgeS001G033082F03LogP2 = N3.frac (5403116326026581058526702150725084752220481) (1735202985602848609121124453839799724164721250625) := rfl
  have hBridge2 : q11EdgeS001G033082F03LogP1 = N3.frac (2324460437612690593441) (1317271037259549181925025) := rfl
  have hBridge3 : q11EdgeS001G033082F03LogY = N3.frac (48212658479) (1147724286255) := rfl
  have hInt4 : (1147724286255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1147724286255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1317271037259549181925025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (48212658479 : Int) * (48212658479 : Int) * (1317271037259549181925025 : Int) = (2324460437612690593441 : Int) * 1147724286255 * 1147724286255 := rfl
  have hBridge8 : (q11EdgeS001G033082F03LogY * q11EdgeS001G033082F03LogY) = N3.frac (2324460437612690593441) (1317271037259549181925025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082F03LogY ^ 2) = (q11EdgeS001G033082F03LogY * q11EdgeS001G033082F03LogY) := pow_two q11EdgeS001G033082F03LogY
  have hBridge10 : (q11EdgeS001G033082F03LogY ^ 2) = N3.frac (2324460437612690593441) (1317271037259549181925025) := hBridge9.trans hBridge8
  have hInt11 : (1317271037259549181925025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1317271037259549181925025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1735202985602848609121124453839799724164721250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2324460437612690593441 : Int) * (2324460437612690593441 : Int) * (1735202985602848609121124453839799724164721250625 : Int) = (5403116326026581058526702150725084752220481 : Int) * 1317271037259549181925025 * 1317271037259549181925025 := rfl
  have hBridge15 : (q11EdgeS001G033082F03LogP1 * (q11EdgeS001G033082F03LogY ^ 2)) = N3.frac (5403116326026581058526702150725084752220481) (1735202985602848609121124453839799724164721250625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1735202985602848609121124453839799724164721250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1735202985602848609121124453839799724164721250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5403116326026581058526702150725084752220481 : Int) * 1735202985602848609121124453839799724164721250625 = (5403116326026581058526702150725084752220481 : Int) * 1735202985602848609121124453839799724164721250625 := rfl
  have hBridge19 : (q11EdgeS001G033082F03LogP1 * (q11EdgeS001G033082F03LogY ^ 2)) = q11EdgeS001G033082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082F03LogY ^ 2) 1 q11EdgeS001G033082F03LogP1 q11EdgeS001G033082F03LogP2 q11EdgeS001G033082F03LogP1_exact hBridge19
theorem q11EdgeS001G033082F03LogP3_exact : (q11EdgeS001G033082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G033082F03LogP3 := by
  have hBridge1 : q11EdgeS001G033082F03LogP3 = N3.frac (12559330139668019629142882239732285463880859190893183946364465121) (2285732636700930972878071557437263630968236792150870697663485762984390625) := rfl
  have hBridge2 : q11EdgeS001G033082F03LogP2 = N3.frac (5403116326026581058526702150725084752220481) (1735202985602848609121124453839799724164721250625) := rfl
  have hBridge3 : q11EdgeS001G033082F03LogY = N3.frac (48212658479) (1147724286255) := rfl
  have hInt4 : (1147724286255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1147724286255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1317271037259549181925025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (48212658479 : Int) * (48212658479 : Int) * (1317271037259549181925025 : Int) = (2324460437612690593441 : Int) * 1147724286255 * 1147724286255 := rfl
  have hBridge8 : (q11EdgeS001G033082F03LogY * q11EdgeS001G033082F03LogY) = N3.frac (2324460437612690593441) (1317271037259549181925025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082F03LogY ^ 2) = (q11EdgeS001G033082F03LogY * q11EdgeS001G033082F03LogY) := pow_two q11EdgeS001G033082F03LogY
  have hBridge10 : (q11EdgeS001G033082F03LogY ^ 2) = N3.frac (2324460437612690593441) (1317271037259549181925025) := hBridge9.trans hBridge8
  have hInt11 : (1735202985602848609121124453839799724164721250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1317271037259549181925025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2285732636700930972878071557437263630968236792150870697663485762984390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5403116326026581058526702150725084752220481 : Int) * (2324460437612690593441 : Int) * (2285732636700930972878071557437263630968236792150870697663485762984390625 : Int) = (12559330139668019629142882239732285463880859190893183946364465121 : Int) * 1735202985602848609121124453839799724164721250625 * 1317271037259549181925025 := rfl
  have hBridge15 : (q11EdgeS001G033082F03LogP2 * (q11EdgeS001G033082F03LogY ^ 2)) = N3.frac (12559330139668019629142882239732285463880859190893183946364465121) (2285732636700930972878071557437263630968236792150870697663485762984390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2285732636700930972878071557437263630968236792150870697663485762984390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2285732636700930972878071557437263630968236792150870697663485762984390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12559330139668019629142882239732285463880859190893183946364465121 : Int) * 2285732636700930972878071557437263630968236792150870697663485762984390625 = (12559330139668019629142882239732285463880859190893183946364465121 : Int) * 2285732636700930972878071557437263630968236792150870697663485762984390625 := rfl
  have hBridge19 : (q11EdgeS001G033082F03LogP2 * (q11EdgeS001G033082F03LogY ^ 2)) = q11EdgeS001G033082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082F03LogY ^ 2) 2 q11EdgeS001G033082F03LogP2 q11EdgeS001G033082F03LogP3 q11EdgeS001G033082F03LogP2_exact hBridge19
theorem q11EdgeS001G033082F03LogP4_exact : (q11EdgeS001G033082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G033082F03LogP4 := by
  have hBridge1 : q11EdgeS001G033082F03LogP4 = N3.frac (29193666032574979378576678347716436290024002880631418364877033131370936326460035871361) (3010929401245039637463573203237904684386688969975427791017312324715999963900752745407464062890625) := rfl
  have hBridge2 : q11EdgeS001G033082F03LogP3 = N3.frac (12559330139668019629142882239732285463880859190893183946364465121) (2285732636700930972878071557437263630968236792150870697663485762984390625) := rfl
  have hBridge3 : q11EdgeS001G033082F03LogY = N3.frac (48212658479) (1147724286255) := rfl
  have hInt4 : (1147724286255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1147724286255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1317271037259549181925025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (48212658479 : Int) * (48212658479 : Int) * (1317271037259549181925025 : Int) = (2324460437612690593441 : Int) * 1147724286255 * 1147724286255 := rfl
  have hBridge8 : (q11EdgeS001G033082F03LogY * q11EdgeS001G033082F03LogY) = N3.frac (2324460437612690593441) (1317271037259549181925025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082F03LogY ^ 2) = (q11EdgeS001G033082F03LogY * q11EdgeS001G033082F03LogY) := pow_two q11EdgeS001G033082F03LogY
  have hBridge10 : (q11EdgeS001G033082F03LogY ^ 2) = N3.frac (2324460437612690593441) (1317271037259549181925025) := hBridge9.trans hBridge8
  have hInt11 : (2285732636700930972878071557437263630968236792150870697663485762984390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1317271037259549181925025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3010929401245039637463573203237904684386688969975427791017312324715999963900752745407464062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12559330139668019629142882239732285463880859190893183946364465121 : Int) * (2324460437612690593441 : Int) * (3010929401245039637463573203237904684386688969975427791017312324715999963900752745407464062890625 : Int) = (29193666032574979378576678347716436290024002880631418364877033131370936326460035871361 : Int) * 2285732636700930972878071557437263630968236792150870697663485762984390625 * 1317271037259549181925025 := rfl
  have hBridge15 : (q11EdgeS001G033082F03LogP3 * (q11EdgeS001G033082F03LogY ^ 2)) = N3.frac (29193666032574979378576678347716436290024002880631418364877033131370936326460035871361) (3010929401245039637463573203237904684386688969975427791017312324715999963900752745407464062890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3010929401245039637463573203237904684386688969975427791017312324715999963900752745407464062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3010929401245039637463573203237904684386688969975427791017312324715999963900752745407464062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29193666032574979378576678347716436290024002880631418364877033131370936326460035871361 : Int) * 3010929401245039637463573203237904684386688969975427791017312324715999963900752745407464062890625 = (29193666032574979378576678347716436290024002880631418364877033131370936326460035871361 : Int) * 3010929401245039637463573203237904684386688969975427791017312324715999963900752745407464062890625 := rfl
  have hBridge19 : (q11EdgeS001G033082F03LogP3 * (q11EdgeS001G033082F03LogY ^ 2)) = q11EdgeS001G033082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082F03LogY ^ 2) 3 q11EdgeS001G033082F03LogP3 q11EdgeS001G033082F03LogP4 q11EdgeS001G033082F03LogP3_exact hBridge19
theorem q11EdgeS001G033082F03LogP5_exact : (q11EdgeS001G033082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G033082F03LogP5 := by
  have hBridge1 : q11EdgeS001G033082F03LogP5 = N3.frac (67859521721597977367809062342929867909576811174126240281420251086576020362753547136338089733551318626343201) (3966210095493326717274900510757506594187897999789765020925647128666228666026540315420374980625469428458858656103525390625) := rfl
  have hBridge2 : q11EdgeS001G033082F03LogP4 = N3.frac (29193666032574979378576678347716436290024002880631418364877033131370936326460035871361) (3010929401245039637463573203237904684386688969975427791017312324715999963900752745407464062890625) := rfl
  have hBridge3 : q11EdgeS001G033082F03LogY = N3.frac (48212658479) (1147724286255) := rfl
  have hInt4 : (1147724286255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1147724286255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1317271037259549181925025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (48212658479 : Int) * (48212658479 : Int) * (1317271037259549181925025 : Int) = (2324460437612690593441 : Int) * 1147724286255 * 1147724286255 := rfl
  have hBridge8 : (q11EdgeS001G033082F03LogY * q11EdgeS001G033082F03LogY) = N3.frac (2324460437612690593441) (1317271037259549181925025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082F03LogY ^ 2) = (q11EdgeS001G033082F03LogY * q11EdgeS001G033082F03LogY) := pow_two q11EdgeS001G033082F03LogY
  have hBridge10 : (q11EdgeS001G033082F03LogY ^ 2) = N3.frac (2324460437612690593441) (1317271037259549181925025) := hBridge9.trans hBridge8
  have hInt11 : (3010929401245039637463573203237904684386688969975427791017312324715999963900752745407464062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1317271037259549181925025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3966210095493326717274900510757506594187897999789765020925647128666228666026540315420374980625469428458858656103525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29193666032574979378576678347716436290024002880631418364877033131370936326460035871361 : Int) * (2324460437612690593441 : Int) * (3966210095493326717274900510757506594187897999789765020925647128666228666026540315420374980625469428458858656103525390625 : Int) = (67859521721597977367809062342929867909576811174126240281420251086576020362753547136338089733551318626343201 : Int) * 3010929401245039637463573203237904684386688969975427791017312324715999963900752745407464062890625 * 1317271037259549181925025 := rfl
  have hBridge15 : (q11EdgeS001G033082F03LogP4 * (q11EdgeS001G033082F03LogY ^ 2)) = N3.frac (67859521721597977367809062342929867909576811174126240281420251086576020362753547136338089733551318626343201) (3966210095493326717274900510757506594187897999789765020925647128666228666026540315420374980625469428458858656103525390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3966210095493326717274900510757506594187897999789765020925647128666228666026540315420374980625469428458858656103525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3966210095493326717274900510757506594187897999789765020925647128666228666026540315420374980625469428458858656103525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (67859521721597977367809062342929867909576811174126240281420251086576020362753547136338089733551318626343201 : Int) * 3966210095493326717274900510757506594187897999789765020925647128666228666026540315420374980625469428458858656103525390625 = (67859521721597977367809062342929867909576811174126240281420251086576020362753547136338089733551318626343201 : Int) * 3966210095493326717274900510757506594187897999789765020925647128666228666026540315420374980625469428458858656103525390625 := rfl
  have hBridge19 : (q11EdgeS001G033082F03LogP4 * (q11EdgeS001G033082F03LogY ^ 2)) = q11EdgeS001G033082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082F03LogY ^ 2) 4 q11EdgeS001G033082F03LogP4 q11EdgeS001G033082F03LogP5 q11EdgeS001G033082F03LogP4_exact hBridge19
theorem q11EdgeS001G033082F03LogP6_exact : (q11EdgeS001G033082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G033082F03LogP6 := by
  have hBridge1 : q11EdgeS001G033082F03LogP6 = N3.frac (157736773557173517444921857526515226158314657607038322143164925964025753610676495684648105529586661990577823686041129756425544641) (5224573686479790097072582243895203892931037942120320374346685923693462424397975438636493676579407474843761878112026985111010222836587402587890625) := rfl
  have hBridge2 : q11EdgeS001G033082F03LogP5 = N3.frac (67859521721597977367809062342929867909576811174126240281420251086576020362753547136338089733551318626343201) (3966210095493326717274900510757506594187897999789765020925647128666228666026540315420374980625469428458858656103525390625) := rfl
  have hBridge3 : q11EdgeS001G033082F03LogY = N3.frac (48212658479) (1147724286255) := rfl
  have hInt4 : (1147724286255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1147724286255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1317271037259549181925025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (48212658479 : Int) * (48212658479 : Int) * (1317271037259549181925025 : Int) = (2324460437612690593441 : Int) * 1147724286255 * 1147724286255 := rfl
  have hBridge8 : (q11EdgeS001G033082F03LogY * q11EdgeS001G033082F03LogY) = N3.frac (2324460437612690593441) (1317271037259549181925025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082F03LogY ^ 2) = (q11EdgeS001G033082F03LogY * q11EdgeS001G033082F03LogY) := pow_two q11EdgeS001G033082F03LogY
  have hBridge10 : (q11EdgeS001G033082F03LogY ^ 2) = N3.frac (2324460437612690593441) (1317271037259549181925025) := hBridge9.trans hBridge8
  have hInt11 : (3966210095493326717274900510757506594187897999789765020925647128666228666026540315420374980625469428458858656103525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1317271037259549181925025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5224573686479790097072582243895203892931037942120320374346685923693462424397975438636493676579407474843761878112026985111010222836587402587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (67859521721597977367809062342929867909576811174126240281420251086576020362753547136338089733551318626343201 : Int) * (2324460437612690593441 : Int) * (5224573686479790097072582243895203892931037942120320374346685923693462424397975438636493676579407474843761878112026985111010222836587402587890625 : Int) = (157736773557173517444921857526515226158314657607038322143164925964025753610676495684648105529586661990577823686041129756425544641 : Int) * 3966210095493326717274900510757506594187897999789765020925647128666228666026540315420374980625469428458858656103525390625 * 1317271037259549181925025 := rfl
  have hBridge15 : (q11EdgeS001G033082F03LogP5 * (q11EdgeS001G033082F03LogY ^ 2)) = N3.frac (157736773557173517444921857526515226158314657607038322143164925964025753610676495684648105529586661990577823686041129756425544641) (5224573686479790097072582243895203892931037942120320374346685923693462424397975438636493676579407474843761878112026985111010222836587402587890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5224573686479790097072582243895203892931037942120320374346685923693462424397975438636493676579407474843761878112026985111010222836587402587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5224573686479790097072582243895203892931037942120320374346685923693462424397975438636493676579407474843761878112026985111010222836587402587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (157736773557173517444921857526515226158314657607038322143164925964025753610676495684648105529586661990577823686041129756425544641 : Int) * 5224573686479790097072582243895203892931037942120320374346685923693462424397975438636493676579407474843761878112026985111010222836587402587890625 = (157736773557173517444921857526515226158314657607038322143164925964025753610676495684648105529586661990577823686041129756425544641 : Int) * 5224573686479790097072582243895203892931037942120320374346685923693462424397975438636493676579407474843761878112026985111010222836587402587890625 := rfl
  have hBridge19 : (q11EdgeS001G033082F03LogP5 * (q11EdgeS001G033082F03LogY ^ 2)) = q11EdgeS001G033082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082F03LogY ^ 2) 5 q11EdgeS001G033082F03LogP5 q11EdgeS001G033082F03LogP6 q11EdgeS001G033082F03LogP5_exact hBridge19
def q11EdgeS001G033082F03LogPositive : QI := ⟨((3903046077953 : Rat) / 1099511627776), ((3903046077955 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G033082F03LogPositive_exact : logPos q11EdgeS001G033082F03LogArgument q11EdgeS001G033082F03LogK = q11EdgeS001G033082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G033082F03LogArgument q11EdgeS001G033082F03LogK q11EdgeS001G033082F03LogDown q11EdgeS001G033082F03LogUp q11EdgeS001G033082F03LogY q11EdgeS001G033082F03LogH0 q11EdgeS001G033082F03LogP6 q11EdgeS001G033082F03LogPositive
    q11EdgeS001G033082F03LogDown_exact q11EdgeS001G033082F03LogUp_exact q11EdgeS001G033082F03LogY_exact q11EdgeS001G033082F03LogH0_exact q11EdgeS001G033082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082F03LogDown = N3.frac (597968472367) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G033082F03LogUp = N3.frac (1195936944735) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G033082F03LogY = N3.frac (48212658479) (1147724286255) := rfl
  have hBridge7 : q11EdgeS001G033082F03LogH0 = N3.frac (305578003298616861366722511069244638845034370928523284736802942958407737419903625843957456623152532347588909246406168200732) (305398177352986157230167339328328007752468145983811906611274828907299607284043604287368873508161145991332116519971455078125) := rfl
  have hBridge8 : q11EdgeS001G033082F03LogP6 = N3.frac (157736773557173517444921857526515226158314657607038322143164925964025753610676495684648105529586661990577823686041129756425544641) (5224573686479790097072582243895203892931037942120320374346685923693462424397975438636493676579407474843761878112026985111010222836587402587890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (597968472367 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 597968472366 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G033082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1147724286255 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1147724286254 rfl
  have hInt15 : (0 : Int) * 1147724286255 ≤ (48212658479 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48212658479 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G033082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1147724286255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (305398177352986157230167339328328007752468145983811906611274828907299607284043604287368873508161145991332116519971455078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (350512905126033942499889017284817653800227609563893665299596118743277683329520744781018098259057629200424507849542732732514810888671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (48212658479 : Int) * (305578003298616861366722511069244638845034370928523284736802942958407737419903625843957456623152532347588909246406168200732 : Int) * (350512905126033942499889017284817653800227609563893665299596118743277683329520744781018098259057629200424507849542732732514810888671875 : Int) = (14732727911730950190144681601742788893137339130593499246814753691175830145856922129908519001977509646398304200585105845580921833806628 : Int) * 1147724286255 * 305398177352986157230167339328328007752468145983811906611274828907299607284043604287368873508161145991332116519971455078125 := rfl
  have hBridge21 : (q11EdgeS001G033082F03LogY * q11EdgeS001G033082F03LogH0) = N3.frac (14732727911730950190144681601742788893137339130593499246814753691175830145856922129908519001977509646398304200585105845580921833806628) (350512905126033942499889017284817653800227609563893665299596118743277683329520744781018098259057629200424507849542732732514810888671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (350512905126033942499889017284817653800227609563893665299596118743277683329520744781018098259057629200424507849542732732514810888671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (350512905126033942499889017284817653800227609563893665299596118743277683329520744781018098259057629200424507849542732732514810888671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (14732727911730950190144681601742788893137339130593499246814753691175830145856922129908519001977509646398304200585105845580921833806628 : Int) * (350512905126033942499889017284817653800227609563893665299596118743277683329520744781018098259057629200424507849542732732514810888671875 : Int) = (29465455823461900380289363203485577786274678261186998493629507382351660291713844259817038003955019292796608401170211691161843667613256 : Int) * 1 * 350512905126033942499889017284817653800227609563893665299596118743277683329520744781018098259057629200424507849542732732514810888671875 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G033082F03LogY * q11EdgeS001G033082F03LogH0)) = N3.frac (29465455823461900380289363203485577786274678261186998493629507382351660291713844259817038003955019292796608401170211691161843667613256) (350512905126033942499889017284817653800227609563893665299596118743277683329520744781018098259057629200424507849542732732514810888671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1147724286255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (5224573686479790097072582243895203892931037942120320374346685923693462424397975438636493676579407474843761878112026985111010222836587402587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5996370105301671232644846620804409219031972962056368702978984513695734554451828258376090255347921253895868469195304478417833719947130778135111107484130859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (48212658479 : Int) * (157736773557173517444921857526515226158314657607038322143164925964025753610676495684648105529586661990577823686041129756425544641 : Int) * (5996370105301671232644846620804409219031972962056368702978984513695734554451828258376090255347921253895868469195304478417833719947130778135111107484130859375 : Int) = (7604909193091364777115166209768174285764271773427958012153593919674893498792147014596456395192313164585338929246177908493869239568101661039 : Int) * 1147724286255 * 5224573686479790097072582243895203892931037942120320374346685923693462424397975438636493676579407474843761878112026985111010222836587402587890625 := rfl
  have hBridge31 : (q11EdgeS001G033082F03LogY * q11EdgeS001G033082F03LogP6) = N3.frac (7604909193091364777115166209768174285764271773427958012153593919674893498792147014596456395192313164585338929246177908493869239568101661039) (5996370105301671232644846620804409219031972962056368702978984513695734554451828258376090255347921253895868469195304478417833719947130778135111107484130859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1147724286255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1147724286255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1317271037259549181925025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (48212658479 : Int) * (48212658479 : Int) * (1317271037259549181925025 : Int) = (2324460437612690593441 : Int) * 1147724286255 * 1147724286255 := rfl
  have hBridge36 : (q11EdgeS001G033082F03LogY * q11EdgeS001G033082F03LogY) = N3.frac (2324460437612690593441) (1317271037259549181925025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G033082F03LogY ^ 2) = (q11EdgeS001G033082F03LogY * q11EdgeS001G033082F03LogY) := pow_two q11EdgeS001G033082F03LogY
  have hBridge38 : (q11EdgeS001G033082F03LogY ^ 2) = N3.frac (2324460437612690593441) (1317271037259549181925025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1317271037259549181925025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1317271037259549181925025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1317271037259549181925025 - (2324460437612690593441 : Int) * 1) * (1317271037259549181925025 : Int) = (1314946576821936491331584 : Int) * 1 * 1317271037259549181925025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G033082F03LogY ^ 2)) = N3.frac (1314946576821936491331584) (1317271037259549181925025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (5996370105301671232644846620804409219031972962056368702978984513695734554451828258376090255347921253895868469195304478417833719947130778135111107484130859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1317271037259549181925025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5985788892563513357866787873210924366173600689136203918672122100876299056923842225748260819817295795218025534391542340069508365647317428266126540800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1314946576821936491331584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (7604909193091364777115166209768174285764271773427958012153593919674893498792147014596456395192313164585338929246177908493869239568101661039 : Int) * 1317271037259549181925025 * (5985788892563513357866787873210924366173600689136203918672122100876299056923842225748260819817295795218025534391542340069508365647317428266126540800000000000 : Int) = (7604909193091364777115166209768174285764271773427958012153593919674893498792147014596456395192313164585338929246177908493869239568101661039 : Int) * 5996370105301671232644846620804409219031972962056368702978984513695734554451828258376090255347921253895868469195304478417833719947130778135111107484130859375 * (1314946576821936491331584 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G033082F03LogY * q11EdgeS001G033082F03LogP6) / ((1 : Rat) - (q11EdgeS001G033082F03LogY ^ 2))) = N3.frac (7604909193091364777115166209768174285764271773427958012153593919674893498792147014596456395192313164585338929246177908493869239568101661039) (5985788892563513357866787873210924366173600689136203918672122100876299056923842225748260819817295795218025534391542340069508365647317428266126540800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5985788892563513357866787873210924366173600689136203918672122100876299056923842225748260819817295795218025534391542340069508365647317428266126540800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2992894446281756678933393936605462183086800344568101959336061050438149528461921112874130409908647897609012767195771170034754182823658714133063270400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (7604909193091364777115166209768174285764271773427958012153593919674893498792147014596456395192313164585338929246177908493869239568101661039 : Int) * (2992894446281756678933393936605462183086800344568101959336061050438149528461921112874130409908647897609012767195771170034754182823658714133063270400000000000 : Int) = (7604909193091364777115166209768174285764271773427958012153593919674893498792147014596456395192313164585338929246177908493869239568101661039 : Int) * 1 * 5985788892563513357866787873210924366173600689136203918672122100876299056923842225748260819817295795218025534391542340069508365647317428266126540800000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G033082F03LogY * q11EdgeS001G033082F03LogP6) / ((1 : Rat) - (q11EdgeS001G033082F03LogY ^ 2)))) = N3.frac (7604909193091364777115166209768174285764271773427958012153593919674893498792147014596456395192313164585338929246177908493869239568101661039) (2992894446281756678933393936605462183086800344568101959336061050438149528461921112874130409908647897609012767195771170034754182823658714133063270400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS001G033082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G033082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G033082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G033082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1195936944735 : Int) * 549755813888 - (597968472367 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS001G033082F03LogUp - q11EdgeS001G033082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1195936944734 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (597968472367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1195936944734 : Int) = (1 : Int) * 1099511627776 * (597968472367 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G033082F03LogUp - q11EdgeS001G033082F03LogDown) / q11EdgeS001G033082F03LogDown) = N3.frac (1) (1195936944734) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (350512905126033942499889017284817653800227609563893665299596118743277683329520744781018098259057629200424507849542732732514810888671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2992894446281756678933393936605462183086800344568101959336061050438149528461921112874130409908647897609012767195771170034754182823658714133063270400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10973946303033107822755777767553361337984934596749707184232223851606548271027044080538478169665042291233046813051160956794098670353415285154565324800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((29465455823461900380289363203485577786274678261186998493629507382351660291713844259817038003955019292796608401170211691161843667613256 : Int) * 2992894446281756678933393936605462183086800344568101959336061050438149528461921112874130409908647897609012767195771170034754182823658714133063270400000000000 - (7604909193091364777115166209768174285764271773427958012153593919674893498792147014596456395192313164585338929246177908493869239568101661039 : Int) * 350512905126033942499889017284817653800227609563893665299596118743277683329520744781018098259057629200424507849542732732514810888671875) * (10973946303033107822755777767553361337984934596749707184232223851606548271027044080538478169665042291233046813051160956794098670353415285154565324800000000000 : Int) = (922511911179981394651920092193023134083411301285079909382275033102810893268361490842263717832715206744146719780412950321139889998054765047771710926640811369 : Int) * 350512905126033942499889017284817653800227609563893665299596118743277683329520744781018098259057629200424507849542732732514810888671875 * 2992894446281756678933393936605462183086800344568101959336061050438149528461921112874130409908647897609012767195771170034754182823658714133063270400000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G033082F03LogY * q11EdgeS001G033082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G033082F03LogY * q11EdgeS001G033082F03LogP6) / ((1 : Rat) - (q11EdgeS001G033082F03LogY ^ 2))))) = N3.frac (922511911179981394651920092193023134083411301285079909382275033102810893268361490842263717832715206744146719780412950321139889998054765047771710926640811369) (10973946303033107822755777767553361337984934596749707184232223851606548271027044080538478169665042291233046813051160956794098670353415285154565324800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G033082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (10973946303033107822755777767553361337984934596749707184232223851606548271027044080538478169665042291233046813051160956794098670353415285154565324800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (21433488873111538716319878452252658863251825384276771844203562210169039591849695469801715175127035725064544556740548743738473965534014228817510400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((922511911179981394651920092193023134083411301285079909382275033102810893268361490842263717832715206744146719780412950321139889998054765047771710926640811369 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 10973946303033107822755777767553361337984934596749707184232223851606548271027044080538478169665042291233046813051160956794098670353415285154565324800000000000) * (21433488873111538716319878452252658863251825384276771844203562210169039591849695469801715175127035725064544556740548743738473965534014228817510400000000000000000000 : Int) = (76084592986324513389520586055986520639053935311864179692522308069037499906443161821220472093881299577979945256282822531071654177734098726699302419773462829483155309 : Int) * 10973946303033107822755777767553361337984934596749707184232223851606548271027044080538478169665042291233046813051160956794098670353415285154565324800000000000 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G033082F03LogY * q11EdgeS001G033082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G033082F03LogY * q11EdgeS001G033082F03LogP6) / ((1 : Rat) - (q11EdgeS001G033082F03LogY ^ 2))))) + ((q11EdgeS001G033082F03LogK : Rat) * L2.lo)) = N3.frac (76084592986324513389520586055986520639053935311864179692522308069037499906443161821220472093881299577979945256282822531071654177734098726699302419773462829483155309) (21433488873111538716319878452252658863251825384276771844203562210169039591849695469801715175127035725064544556740548743738473965534014228817510400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (350512905126033942499889017284817653800227609563893665299596118743277683329520744781018098259057629200424507849542732732514810888671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2992894446281756678933393936605462183086800344568101959336061050438149528461921112874130409908647897609012767195771170034754182823658714133063270400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6584367781819864693653466660532016802790960758049824310539334310963928962616226448323086901799025374739828087830696574076459202212049171092739194880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((29465455823461900380289363203485577786274678261186998493629507382351660291713844259817038003955019292796608401170211691161843667613256 : Int) * 2992894446281756678933393936605462183086800344568101959336061050438149528461921112874130409908647897609012767195771170034754182823658714133063270400000000000 + (7604909193091364777115166209768174285764271773427958012153593919674893498792147014596456395192313164585338929246177908493869239568101661039 : Int) * 350512905126033942499889017284817653800227609563893665299596118743277683329520744781018098259057629200424507849542732732514810888671875) * (6584367781819864693653466660532016802790960758049824310539334310963928962616226448323086901799025374739828087830696574076459202212049171092739194880000000000 : Int) = (553507146707988870252752504917818899756778103751014802992160822944701789436830141074889625385075988270896170714425694368175222682015656401687680655631795393 : Int) * 350512905126033942499889017284817653800227609563893665299596118743277683329520744781018098259057629200424507849542732732514810888671875 * 2992894446281756678933393936605462183086800344568101959336061050438149528461921112874130409908647897609012767195771170034754182823658714133063270400000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G033082F03LogY * q11EdgeS001G033082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G033082F03LogY * q11EdgeS001G033082F03LogP6) / ((1 : Rat) - (q11EdgeS001G033082F03LogY ^ 2))))) = N3.frac (553507146707988870252752504917818899756778103751014802992160822944701789436830141074889625385075988270896170714425694368175222682015656401687680655631795393) (6584367781819864693653466660532016802790960758049824310539334310963928962616226448323086901799025374739828087830696574076459202212049171092739194880000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (6584367781819864693653466660532016802790960758049824310539334310963928962616226448323086901799025374739828087830696574076459202212049171092739194880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1195936944734 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (6584367781819864693653466660532016802790960758049824310539334310963928962616226448323086901799025374739828087830696574076459202212049171092739194880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((553507146707988870252752504917818899756778103751014802992160822944701789436830141074889625385075988270896170714425694368175222682015656401687680655631795393 : Int) * 1195936944734 + (1 : Int) * 6584367781819864693653466660532016802790960758049824310539334310963928962616226448323086901799025374739828087830696574076459202212049171092739194880000000000) * (6584367781819864693653466660532016802790960758049824310539334310963928962616226448323086901799025374739828087830696574076459202212049171092739194880000000000 : Int) = (553507146713494484750918508268577182043837744584460938582316453079132273083041470061392705577763660640658061651824982653544571530072780346291000975631795393 : Int) * 6584367781819864693653466660532016802790960758049824310539334310963928962616226448323086901799025374739828087830696574076459202212049171092739194880000000000 * 1195936944734 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G033082F03LogY * q11EdgeS001G033082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G033082F03LogY * q11EdgeS001G033082F03LogP6) / ((1 : Rat) - (q11EdgeS001G033082F03LogY ^ 2))))) + ((q11EdgeS001G033082F03LogUp - q11EdgeS001G033082F03LogDown) / q11EdgeS001G033082F03LogDown)) = N3.frac (553507146713494484750918508268577182043837744584460938582316453079132273083041470061392705577763660640658061651824982653544571530072780346291000975631795393) (6584367781819864693653466660532016802790960758049824310539334310963928962616226448323086901799025374739828087830696574076459202212049171092739194880000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G033082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (6584367781819864693653466660532016802790960758049824310539334310963928962616226448323086901799025374739828087830696574076459202212049171092739194880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (64300466619334616148959635356757976589755476152830315532610686630507118775549086409405145525381107175193633670221646231215421896602042686452531200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((553507146713494484750918508268577182043837744584460938582316453079132273083041470061392705577763660640658061651824982653544571530072780346291000975631795393 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 6584367781819864693653466660532016802790960758049824310539334310963928962616226448323086901799025374739828087830696574076459202212049171092739194880000000000) * (64300466619334616148959635356757976589755476152830315532610686630507118775549086409405145525381107175193633670221646231215421896602042686452531200000000000000000000 : Int) = (228253778959027306262240354768173064115033468993366690219821867927890769823574810142478351044253426749914303193580619344529022864944419267871445056495266949651259833 : Int) * 6584367781819864693653466660532016802790960758049824310539334310963928962616226448323086901799025374739828087830696574076459202212049171092739194880000000000 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G033082F03LogY * q11EdgeS001G033082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G033082F03LogY * q11EdgeS001G033082F03LogP6) / ((1 : Rat) - (q11EdgeS001G033082F03LogY ^ 2))))) + ((q11EdgeS001G033082F03LogUp - q11EdgeS001G033082F03LogDown) / q11EdgeS001G033082F03LogDown)) + ((q11EdgeS001G033082F03LogK : Rat) * L2.hi)) = N3.frac (228253778959027306262240354768173064115033468993366690219821867927890769823574810142478351044253426749914303193580619344529022864944419267871445056495266949651259833) (64300466619334616148959635356757976589755476152830315532610686630507118775549086409405145525381107175193633670221646231215421896602042686452531200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (21433488873111538716319878452252658863251825384276771844203562210169039591849695469801715175127035725064544556740548743738473965534014228817510400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3903046077953 : Int) * 21433488873111538716319878452252658863251825384276771844203562210169039591849695469801715175127035725064544556740548743738473965534014228817510400000000000000000000 ≤ (76084592986324513389520586055986520639053935311864179692522308069037499906443161821220472093881299577979945256282822531071654177734098726699302419773462829483155309 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20841758041672847844811023329711745536928998793633878828246635601038756387281806046631463462945204654482048516850744726436571291159079559027553613254818571206262784 rfl
  have hInt114 : (76084592986324513389520586055986520639053935311864179692522308069037499906443161821220472093881299577979945256282822531071654177734098726699302419773462829483155309 : Int) * 1099511627776 < ((3903046077953 : Int)+1) * 21433488873111538716319878452252658863251825384276771844203562210169039591849695469801715175127035725064544556740548743738473965534014228817510400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 591730831438690871508855122540913326322826590642893015956926609130283204567889423170251712181831070582496039889804017301902674374934669789956786745181428793737215 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G033082F03LogY * q11EdgeS001G033082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G033082F03LogY * q11EdgeS001G033082F03LogP6) / ((1 : Rat) - (q11EdgeS001G033082F03LogY ^ 2))))) + ((q11EdgeS001G033082F03LogK : Rat) * L2.lo))) = N3.frac (3903046077953) 1099511627776 := root129_rdn_cert (3903046077953 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (64300466619334616148959635356757976589755476152830315532610686630507118775549086409405145525381107175193633670221646231215421896602042686452531200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3903046077955 : Int)-1) * 64300466619334616148959635356757976589755476152830315532610686630507118775549086409405145525381107175193633670221646231215421896602042686452531200000000000000000000 < (228253778959027306262240354768173064115033468993366690219821867927890769823574810142478351044253426749914303193580619344529022864944419267871445056495266949651259833 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57341252685394579057480745348003151418493974025454226568315016060783296029928658482091535194616915810187444770702210297746610080909063020642080650710934510955921407 rfl
  have hInt118 : (228253778959027306262240354768173064115033468993366690219821867927890769823574810142478351044253426749914303193580619344529022864944419267871445056495266949651259833 : Int) * 1099511627776 ≤ (3903046077955 : Int) * 64300466619334616148959635356757976589755476152830315532610686630507118775549086409405145525381107175193633670221646231215421896602042686452531200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6959213933940037091478890008754825171261502127376088964295670569723822745620427927313610330764191365006188899519435933468811815692979665810450549289065489044078592 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G033082F03LogY * q11EdgeS001G033082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G033082F03LogY * q11EdgeS001G033082F03LogP6) / ((1 : Rat) - (q11EdgeS001G033082F03LogY ^ 2))))) + ((q11EdgeS001G033082F03LogUp - q11EdgeS001G033082F03LogDown) / q11EdgeS001G033082F03LogDown)) + ((q11EdgeS001G033082F03LogK : Rat) * L2.hi))) = N3.frac (3903046077955) 1099511627776 := root129_rup_cert (3903046077955 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G033082F03LogPositive.lo = N3.frac (3903046077953) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G033082F03LogPositive.hi = N3.frac (3903046077955) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3903046077953 : Int) * 1099511627776 = (3903046077953 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G033082F03LogY * q11EdgeS001G033082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G033082F03LogY * q11EdgeS001G033082F03LogP6) / ((1 : Rat) - (q11EdgeS001G033082F03LogY ^ 2))))) + ((q11EdgeS001G033082F03LogK : Rat) * L2.lo))) = q11EdgeS001G033082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3903046077955 : Int) * 1099511627776 = (3903046077955 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G033082F03LogY * q11EdgeS001G033082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G033082F03LogY * q11EdgeS001G033082F03LogP6) / ((1 : Rat) - (q11EdgeS001G033082F03LogY ^ 2))))) + ((q11EdgeS001G033082F03LogUp - q11EdgeS001G033082F03LogDown) / q11EdgeS001G033082F03LogDown)) + ((q11EdgeS001G033082F03LogK : Rat) * L2.hi))) = q11EdgeS001G033082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G033082F03LogValue : QI := ⟨((3903046077953 : Rat) / 1099511627776), ((3903046077955 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G033082F03LogValue_exact : logI q11EdgeS001G033082F03LogArgument = q11EdgeS001G033082F03LogValue := by
  refine q11LogI082_exact q11EdgeS001G033082F03LogArgument q11EdgeS001G033082F03LogK q11EdgeS001G033082F03LogPositive q11EdgeS001G033082F03LogValue q11EdgeS001G033082F03LogK_exact q11EdgeS001G033082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082F03LogArgument = N3.frac (875709953088322580888523243750337114147977241) (25159491064179920738934272409712206025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25159491064179920738934272409712206025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25159491064179920738934272409712206024999999 rfl
  have hInt7 : (0 : Int) * 25159491064179920738934272409712206025000000 < (875709953088322580888523243750337114147977241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 875709953088322580888523243750337114147977240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G033082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G033082F03LogPositive.lo = N3.frac (3903046077953) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G033082F03LogPositive.hi = N3.frac (3903046077955) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G033082F03LogValue.lo = N3.frac (3903046077953) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G033082F03LogValue.hi = N3.frac (3903046077955) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3903046077953 : Int) * 1099511627776 = (3903046077953 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G033082F03LogPositive.lo = q11EdgeS001G033082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3903046077955 : Int) * 1099511627776 = (3903046077955 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G033082F03LogPositive.hi = q11EdgeS001G033082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G033082F03AtanMagnitude : Rat := ((29585341377204333005829 : Rat) / 646164594050000000000)
def q11EdgeS001G033082F03AtanReduced : Rat := ((646164594050000000000 : Rat) / 29585341377204333005829)
def q11EdgeS001G033082F03AtanRatio : Rat := ((646164594050000000000 : Rat) / 29585341377204333005829)
def q11EdgeS001G033082F03AtanDown : Rat := ((750440771 : Rat) / 34359738368)
def q11EdgeS001G033082F03AtanUp : Rat := ((24014104673 : Rat) / 1099511627776)
def q11EdgeS001G033082F03AtanIndex : Nat := 0
theorem q11EdgeS001G033082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G033082F03AtanArgument = q11EdgeS001G033082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G033082F03AtanArgument = N3.frac (29585341377204333005829) (646164594050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (646164594050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 646164594049999999999 rfl
  have hInt5 : (0 : Int) * 646164594050000000000 ≤ (29585341377204333005829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29585341377204333005829 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G033082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G033082F03AtanMagnitude = N3.frac (29585341377204333005829) (646164594050000000000) := rfl
  have hInt8 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29585341377204333005829 : Int) * 646164594050000000000 = (29585341377204333005829 : Int) * 646164594050000000000 := rfl
  have hBridge11 : q11EdgeS001G033082F03AtanArgument = q11EdgeS001G033082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G033082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G033082F03AtanMagnitude = q11EdgeS001G033082F03AtanReduced := by
  have hBridge1 : q11EdgeS001G033082F03AtanMagnitude = N3.frac (29585341377204333005829) (646164594050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (646164594050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 646164594049999999999 rfl
  have hInt5 : (1 : Int) * 646164594050000000000 < (29585341377204333005829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28939176783154333005828 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G033082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29585341377204333005829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29585341377204333005829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 646164594050000000000 * (29585341377204333005829 : Int) = (646164594050000000000 : Int) * 1 * (29585341377204333005829 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G033082F03AtanMagnitude) = N3.frac (646164594050000000000) (29585341377204333005829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G033082F03AtanReduced = N3.frac (646164594050000000000) (29585341377204333005829) := rfl
  have hInt14 : (29585341377204333005829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (29585341377204333005829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (646164594050000000000 : Int) * 29585341377204333005829 = (646164594050000000000 : Int) * 29585341377204333005829 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G033082F03AtanMagnitude) = q11EdgeS001G033082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G033082F03AtanIndex_exact : atIdx q11EdgeS001G033082F03AtanReduced = q11EdgeS001G033082F03AtanIndex := by
  have hBridge1 : q11EdgeS001G033082F03AtanReduced = N3.frac (646164594050000000000) (29585341377204333005829) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (29585341377204333005829 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29585341377204333005828 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (646164594050000000000 : Int) * 8 < (1 : Int) * 29585341377204333005829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24416024624804333005828 rfl
  have hBridge13 : q11EdgeS001G033082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G033082F03AtanIndex]
theorem q11EdgeS001G033082F03AtanRatio_exact : (q11EdgeS001G033082F03AtanReduced - (q11EdgeS001G033082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G033082F03AtanReduced * ((q11EdgeS001G033082F03AtanIndex : Rat) / 4)) = q11EdgeS001G033082F03AtanRatio := by
  have hBridge1 : q11EdgeS001G033082F03AtanReduced = N3.frac (646164594050000000000) (29585341377204333005829) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G033082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G033082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G033082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G033082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (29585341377204333005829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29585341377204333005829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((646164594050000000000 : Int) * 1 - (0 : Int) * 29585341377204333005829) * (29585341377204333005829 : Int) = (646164594050000000000 : Int) * 29585341377204333005829 * 1 := rfl
  have hBridge16 : (q11EdgeS001G033082F03AtanReduced - ((q11EdgeS001G033082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (646164594050000000000) (29585341377204333005829) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (29585341377204333005829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (646164594050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 29585341377204333005829 * 1 := rfl
  have hBridge22 : (q11EdgeS001G033082F03AtanReduced * ((q11EdgeS001G033082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G033082F03AtanReduced * ((q11EdgeS001G033082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (29585341377204333005829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29585341377204333005829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (646164594050000000000 : Int) * 1 * (29585341377204333005829 : Int) = (646164594050000000000 : Int) * 29585341377204333005829 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G033082F03AtanReduced - ((q11EdgeS001G033082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G033082F03AtanReduced * ((q11EdgeS001G033082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (646164594050000000000) (29585341377204333005829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G033082F03AtanRatio = N3.frac (646164594050000000000) (29585341377204333005829) := rfl
  have hInt35 : (29585341377204333005829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (29585341377204333005829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (646164594050000000000 : Int) * 29585341377204333005829 = (646164594050000000000 : Int) * 29585341377204333005829 := rfl
  have hBridge38 : ((q11EdgeS001G033082F03AtanReduced - ((q11EdgeS001G033082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G033082F03AtanReduced * ((q11EdgeS001G033082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G033082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G033082F03AtanDown_exact : rdn q11EdgeS001G033082F03AtanRatio = q11EdgeS001G033082F03AtanDown := by
  have hBridge1 : q11EdgeS001G033082F03AtanRatio = N3.frac (646164594050000000000) (29585341377204333005829) := rfl
  have hInt2 : 0 < (29585341377204333005829 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (24014104672 : Int) * 29585341377204333005829 ≤ (646164594050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26096256798878007866912 rfl
  have hInt4 : (646164594050000000000 : Int) * 1099511627776 < ((24014104672 : Int)+1) * 29585341377204333005829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3489084578326325138916 rfl
  have hBridge5 : (rdn q11EdgeS001G033082F03AtanRatio) = N3.frac (24014104672) 1099511627776 := root129_rdn_cert (24014104672 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G033082F03AtanDown = N3.frac (750440771) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24014104672 : Int) * 34359738368 = (750440771 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G033082F03AtanRatio) = q11EdgeS001G033082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G033082F03AtanUp_exact : rup q11EdgeS001G033082F03AtanRatio = q11EdgeS001G033082F03AtanUp := by
  have hBridge1 : q11EdgeS001G033082F03AtanRatio = N3.frac (646164594050000000000) (29585341377204333005829) := rfl
  have hInt2 : 0 < (29585341377204333005829 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((24014104673 : Int)-1) * 29585341377204333005829 < (646164594050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26096256798878007866911 rfl
  have hInt4 : (646164594050000000000 : Int) * 1099511627776 ≤ (24014104673 : Int) * 29585341377204333005829 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3489084578326325138917 rfl
  have hBridge5 : (rup q11EdgeS001G033082F03AtanRatio) = N3.frac (24014104673) 1099511627776 := root129_rup_cert (24014104673 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G033082F03AtanUp = N3.frac (24014104673) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24014104673 : Int) * 1099511627776 = (24014104673 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G033082F03AtanRatio) = q11EdgeS001G033082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G033082F03AtanH0 : Rat := ((7945709454317091365112719063886977255572042991680917894671126547558806465650351783312430031361354741657774477 : Rat) / (3465 * 2 ^ 350))
def q11EdgeS001G033082F03AtanH1 : Rat := ((2243140596844668250412021445956475280780797718933625422281716554081317418812082920071963 : Rat) / (3465 * 2 ^ 280))
def q11EdgeS001G033082F03AtanH2 : Rat := ((1139946260802030366701611190267183000618614780194121631487505287037 : Rat) / (3465 * 2 ^ 210))
def q11EdgeS001G033082F03AtanH3 : Rat := ((137934686401370963497108358007947043512069359 : Rat) / (693 * 2 ^ 140))
def q11EdgeS001G033082F03AtanH4 : Rat := ((12981439375734512667695 : Rat) / (99 * 2 ^ 70))
def q11EdgeS001G033082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G033082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G033082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G033082F03AtanP1 : Rat := ((563161350779074441 : Rat) / (1 * 2 ^ 70))
def q11EdgeS001G033082F03AtanP2 : Rat := ((317150707011311728495067684619462481 : Rat) / (1 * 2 ^ 140))
def q11EdgeS001G033082F03AtanP3 : Rat := ((178607020561028788067708251165709354726381380105548121 : Rat) / (1 * 2 ^ 210))
def q11EdgeS001G033082F03AtanP4 : Rat := ((100584570957774894379333479581377229843350432537029903970861773366675361 : Rat) / (1 * 2 ^ 280))
def q11EdgeS001G033082F03AtanP5 : Rat := ((56645342848114170906926164903659108175287897460974441506495661188953757686408644899548201 : Rat) / (1 * 2 ^ 350))
def q11EdgeS001G033082F03AtanP6 : Rat := ((31900467793687760256723158980959248250383207529004887522768112656274108375960313257688447587914365846630641 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS001G033082F03AtanH6_exact : hsum (-q11EdgeS001G033082F03AtanDown ^ 2) 6 0 = q11EdgeS001G033082F03AtanH6 := by
  have hBridge1 : q11EdgeS001G033082F03AtanDown = N3.frac (750440771) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (750440771 : Int) * (750440771 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (563161350779074441 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G033082F03AtanDown * q11EdgeS001G033082F03AtanDown) = N3.frac (563161350779074441) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F03AtanDown ^ 2) = (q11EdgeS001G033082F03AtanDown * q11EdgeS001G033082F03AtanDown) := pow_two q11EdgeS001G033082F03AtanDown
  have hBridge8 : (q11EdgeS001G033082F03AtanDown ^ 2) = N3.frac (563161350779074441) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082F03AtanDown ^ 2)) = N3.frac (-563161350779074441) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (563161350779074441) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G033082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G033082F03AtanH5_exact : hsum (-q11EdgeS001G033082F03AtanDown ^ 2) 5 1 = q11EdgeS001G033082F03AtanH5 := by
  have hBridge1 : q11EdgeS001G033082F03AtanDown = N3.frac (750440771) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (750440771 : Int) * (750440771 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (563161350779074441 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G033082F03AtanDown * q11EdgeS001G033082F03AtanDown) = N3.frac (563161350779074441) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F03AtanDown ^ 2) = (q11EdgeS001G033082F03AtanDown * q11EdgeS001G033082F03AtanDown) := pow_two q11EdgeS001G033082F03AtanDown
  have hBridge8 : (q11EdgeS001G033082F03AtanDown ^ 2) = N3.frac (563161350779074441) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082F03AtanDown ^ 2)) = N3.frac (-563161350779074441) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (563161350779074441) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-563161350779074441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G033082F03AtanDown ^ 2)) * q11EdgeS001G033082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G033082F03AtanDown ^ 2)) * q11EdgeS001G033082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G033082F03AtanDown ^ 2)) * q11EdgeS001G033082F03AtanH6)) = q11EdgeS001G033082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082F03AtanDown ^ 2) 5 0 q11EdgeS001G033082F03AtanH6 q11EdgeS001G033082F03AtanH5 q11EdgeS001G033082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_15eb53df6bf42e97 : q11EdgeS001G033082F03AtanH4 = N3.frac (12981439375734512667695) (((99 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS001G033082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F03AtanH4_exact : hsum (-q11EdgeS001G033082F03AtanDown ^ 2) 4 2 = q11EdgeS001G033082F03AtanH4 := by
  have hBridge1 : q11EdgeS001G033082F03AtanDown = N3.frac (750440771) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (750440771 : Int) * (750440771 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (563161350779074441 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G033082F03AtanDown * q11EdgeS001G033082F03AtanDown) = N3.frac (563161350779074441) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F03AtanDown ^ 2) = (q11EdgeS001G033082F03AtanDown * q11EdgeS001G033082F03AtanDown) := pow_two q11EdgeS001G033082F03AtanDown
  have hBridge8 : (q11EdgeS001G033082F03AtanDown ^ 2) = N3.frac (563161350779074441) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082F03AtanDown ^ 2)) = N3.frac (-563161350779074441) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (563161350779074441) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082F03AtanH4 = N3.frac (12981439375734512667695) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_15eb53df6bf42e97
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-563161350779074441 : Int) * (1 : Int) * (((11 * 2 ^ 70 : Nat) : Int) : Int) = (-563161350779074441 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G033082F03AtanDown ^ 2)) * q11EdgeS001G033082F03AtanH5) = N3.frac (-563161350779074441) (((11 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 70 : Nat) : Int) + (-563161350779074441 : Int) * 9) * (((99 * 2 ^ 70 : Nat) : Int) : Int) = (12981439375734512667695 : Int) * 9 * ((11 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G033082F03AtanDown ^ 2)) * q11EdgeS001G033082F03AtanH5)) = N3.frac (12981439375734512667695) (((99 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (12981439375734512667695 : Int) * ((99 * 2 ^ 70 : Nat) : Int) = (12981439375734512667695 : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G033082F03AtanDown ^ 2)) * q11EdgeS001G033082F03AtanH5)) = q11EdgeS001G033082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082F03AtanDown ^ 2) 4 1 q11EdgeS001G033082F03AtanH5 q11EdgeS001G033082F03AtanH4 q11EdgeS001G033082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1b9c61b05318e6f8 : q11EdgeS001G033082F03AtanH3 = N3.frac (137934686401370963497108358007947043512069359) (((693 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS001G033082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F03AtanH3_exact : hsum (-q11EdgeS001G033082F03AtanDown ^ 2) 3 3 = q11EdgeS001G033082F03AtanH3 := by
  have hBridge1 : q11EdgeS001G033082F03AtanDown = N3.frac (750440771) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (750440771 : Int) * (750440771 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (563161350779074441 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G033082F03AtanDown * q11EdgeS001G033082F03AtanDown) = N3.frac (563161350779074441) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F03AtanDown ^ 2) = (q11EdgeS001G033082F03AtanDown * q11EdgeS001G033082F03AtanDown) := pow_two q11EdgeS001G033082F03AtanDown
  have hBridge8 : (q11EdgeS001G033082F03AtanDown ^ 2) = N3.frac (563161350779074441) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082F03AtanDown ^ 2)) = N3.frac (-563161350779074441) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (563161350779074441) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082F03AtanH3 = N3.frac (137934686401370963497108358007947043512069359) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_1b9c61b05318e6f8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082F03AtanH4 = N3.frac (12981439375734512667695) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_15eb53df6bf42e97
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-563161350779074441 : Int) * (12981439375734512667695 : Int) * (((99 * 2 ^ 140 : Nat) : Int) : Int) = (-7310644933895313020556972009241900883495 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082F03AtanDown ^ 2)) * q11EdgeS001G033082F03AtanH4) = N3.frac (-7310644933895313020556972009241900883495) (((99 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 140 : Nat) : Int) + (-7310644933895313020556972009241900883495 : Int) * 7) * (((693 * 2 ^ 140 : Nat) : Int) : Int) = (137934686401370963497108358007947043512069359 : Int) * 7 * ((99 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G033082F03AtanDown ^ 2)) * q11EdgeS001G033082F03AtanH4)) = N3.frac (137934686401370963497108358007947043512069359) (((693 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (137934686401370963497108358007947043512069359 : Int) * ((693 * 2 ^ 140 : Nat) : Int) = (137934686401370963497108358007947043512069359 : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G033082F03AtanDown ^ 2)) * q11EdgeS001G033082F03AtanH4)) = q11EdgeS001G033082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082F03AtanDown ^ 2) 3 2 q11EdgeS001G033082F03AtanH4 q11EdgeS001G033082F03AtanH3 q11EdgeS001G033082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ae4e292f79ee4ef0 : q11EdgeS001G033082F03AtanH2 = N3.frac (1139946260802030366701611190267183000618614780194121631487505287037) (((3465 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS001G033082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F03AtanH2_exact : hsum (-q11EdgeS001G033082F03AtanDown ^ 2) 2 4 = q11EdgeS001G033082F03AtanH2 := by
  have hBridge1 : q11EdgeS001G033082F03AtanDown = N3.frac (750440771) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (750440771 : Int) * (750440771 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (563161350779074441 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G033082F03AtanDown * q11EdgeS001G033082F03AtanDown) = N3.frac (563161350779074441) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F03AtanDown ^ 2) = (q11EdgeS001G033082F03AtanDown * q11EdgeS001G033082F03AtanDown) := pow_two q11EdgeS001G033082F03AtanDown
  have hBridge8 : (q11EdgeS001G033082F03AtanDown ^ 2) = N3.frac (563161350779074441) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082F03AtanDown ^ 2)) = N3.frac (-563161350779074441) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (563161350779074441) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082F03AtanH2 = N3.frac (1139946260802030366701611190267183000618614780194121631487505287037) (((3465 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_ae4e292f79ee4ef0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082F03AtanH3 = N3.frac (137934686401370963497108358007947043512069359) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_1b9c61b05318e6f8
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-563161350779074441 : Int) * (137934686401370963497108358007947043512069359 : Int) * (((693 * 2 ^ 210 : Nat) : Int) : Int) = (-77679484313084102356490649012179866884234937989842762616153319 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082F03AtanDown ^ 2)) * q11EdgeS001G033082F03AtanH3) = N3.frac (-77679484313084102356490649012179866884234937989842762616153319) (((693 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 210 : Nat) : Int) + (-77679484313084102356490649012179866884234937989842762616153319 : Int) * 5) * (((3465 * 2 ^ 210 : Nat) : Int) : Int) = (1139946260802030366701611190267183000618614780194121631487505287037 : Int) * 5 * ((693 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G033082F03AtanDown ^ 2)) * q11EdgeS001G033082F03AtanH3)) = N3.frac (1139946260802030366701611190267183000618614780194121631487505287037) (((3465 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1139946260802030366701611190267183000618614780194121631487505287037 : Int) * ((3465 * 2 ^ 210 : Nat) : Int) = (1139946260802030366701611190267183000618614780194121631487505287037 : Int) * ((3465 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G033082F03AtanDown ^ 2)) * q11EdgeS001G033082F03AtanH3)) = q11EdgeS001G033082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082F03AtanDown ^ 2) 2 3 q11EdgeS001G033082F03AtanH3 q11EdgeS001G033082F03AtanH2 q11EdgeS001G033082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_51c95bf01177ef0a : q11EdgeS001G033082F03AtanH1 = N3.frac (2243140596844668250412021445956475280780797718933625422281716554081317418812082920071963) (((3465 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS001G033082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F03AtanH1_exact : hsum (-q11EdgeS001G033082F03AtanDown ^ 2) 1 5 = q11EdgeS001G033082F03AtanH1 := by
  have hBridge1 : q11EdgeS001G033082F03AtanDown = N3.frac (750440771) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (750440771 : Int) * (750440771 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (563161350779074441 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G033082F03AtanDown * q11EdgeS001G033082F03AtanDown) = N3.frac (563161350779074441) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F03AtanDown ^ 2) = (q11EdgeS001G033082F03AtanDown * q11EdgeS001G033082F03AtanDown) := pow_two q11EdgeS001G033082F03AtanDown
  have hBridge8 : (q11EdgeS001G033082F03AtanDown ^ 2) = N3.frac (563161350779074441) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082F03AtanDown ^ 2)) = N3.frac (-563161350779074441) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (563161350779074441) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082F03AtanH1 = N3.frac (2243140596844668250412021445956475280780797718933625422281716554081317418812082920071963) (((3465 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_51c95bf01177ef0a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082F03AtanH2 = N3.frac (1139946260802030366701611190267183000618614780194121631487505287037) (((3465 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_ae4e292f79ee4ef0
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-563161350779074441 : Int) * (1139946260802030366701611190267183000618614780194121631487505287037 : Int) * (((3465 * 2 ^ 280 : Nat) : Int) : Int) = (-641973676048826499957056424689056391182180171595724764126779167117030599932895321317 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((3465 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082F03AtanDown ^ 2)) * q11EdgeS001G033082F03AtanH2) = N3.frac (-641973676048826499957056424689056391182180171595724764126779167117030599932895321317) (((3465 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) + (-641973676048826499957056424689056391182180171595724764126779167117030599932895321317 : Int) * 3) * (((3465 * 2 ^ 280 : Nat) : Int) : Int) = (2243140596844668250412021445956475280780797718933625422281716554081317418812082920071963 : Int) * 3 * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G033082F03AtanDown ^ 2)) * q11EdgeS001G033082F03AtanH2)) = N3.frac (2243140596844668250412021445956475280780797718933625422281716554081317418812082920071963) (((3465 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2243140596844668250412021445956475280780797718933625422281716554081317418812082920071963 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) = (2243140596844668250412021445956475280780797718933625422281716554081317418812082920071963 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G033082F03AtanDown ^ 2)) * q11EdgeS001G033082F03AtanH2)) = q11EdgeS001G033082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082F03AtanDown ^ 2) 1 4 q11EdgeS001G033082F03AtanH2 q11EdgeS001G033082F03AtanH1 q11EdgeS001G033082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_de8faf8f9397d86d : q11EdgeS001G033082F03AtanH0 = N3.frac (7945709454317091365112719063886977255572042991680917894671126547558806465650351783312430031361354741657774477) (((3465 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS001G033082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F03AtanH0_exact : hsum (-q11EdgeS001G033082F03AtanDown ^ 2) 0 6 = q11EdgeS001G033082F03AtanH0 := by
  have hBridge1 : q11EdgeS001G033082F03AtanDown = N3.frac (750440771) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (750440771 : Int) * (750440771 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (563161350779074441 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS001G033082F03AtanDown * q11EdgeS001G033082F03AtanDown) = N3.frac (563161350779074441) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F03AtanDown ^ 2) = (q11EdgeS001G033082F03AtanDown * q11EdgeS001G033082F03AtanDown) := pow_two q11EdgeS001G033082F03AtanDown
  have hBridge8 : (q11EdgeS001G033082F03AtanDown ^ 2) = N3.frac (563161350779074441) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082F03AtanDown ^ 2)) = N3.frac (-563161350779074441) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (563161350779074441) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082F03AtanH0 = N3.frac (7945709454317091365112719063886977255572042991680917894671126547558806465650351783312430031361354741657774477) (((3465 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_de8faf8f9397d86d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082F03AtanH1 = N3.frac (2243140596844668250412021445956475280780797718933625422281716554081317418812082920071963) (((3465 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_51c95bf01177ef0a
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-563161350779074441 : Int) * (2243140596844668250412021445956475280780797718933625422281716554081317418812082920071963 : Int) * (((3465 * 2 ^ 350 : Nat) : Int) : Int) = (-1263250088506422618775338334753994288054695787176199079618780916881299996248076650184255165230762253997683 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082F03AtanDown ^ 2)) * q11EdgeS001G033082F03AtanH1) = N3.frac (-1263250088506422618775338334753994288054695787176199079618780916881299996248076650184255165230762253997683) (((3465 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) + (-1263250088506422618775338334753994288054695787176199079618780916881299996248076650184255165230762253997683 : Int) * 1) * (((3465 * 2 ^ 350 : Nat) : Int) : Int) = (7945709454317091365112719063886977255572042991680917894671126547558806465650351783312430031361354741657774477 : Int) * 1 * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G033082F03AtanDown ^ 2)) * q11EdgeS001G033082F03AtanH1)) = N3.frac (7945709454317091365112719063886977255572042991680917894671126547558806465650351783312430031361354741657774477) (((3465 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (7945709454317091365112719063886977255572042991680917894671126547558806465650351783312430031361354741657774477 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) = (7945709454317091365112719063886977255572042991680917894671126547558806465650351783312430031361354741657774477 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G033082F03AtanDown ^ 2)) * q11EdgeS001G033082F03AtanH1)) = q11EdgeS001G033082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082F03AtanDown ^ 2) 0 5 q11EdgeS001G033082F03AtanH1 q11EdgeS001G033082F03AtanH0 q11EdgeS001G033082F03AtanH1_exact hBridge33
theorem q11EdgeS001G033082F03AtanP0_exact : (q11EdgeS001G033082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G033082F03AtanP0 := by
  have hBridge1 : q11EdgeS001G033082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G033082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d433880ea16b3ec0 : q11EdgeS001G033082F03AtanP1 = N3.frac (563161350779074441) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS001G033082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F03AtanP1_exact : (q11EdgeS001G033082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G033082F03AtanP1 := by
  have hBridge1 : q11EdgeS001G033082F03AtanP1 = N3.frac (563161350779074441) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_d433880ea16b3ec0
  have hBridge2 : q11EdgeS001G033082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G033082F03AtanDown = N3.frac (750440771) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (750440771 : Int) * (750440771 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (563161350779074441 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS001G033082F03AtanDown * q11EdgeS001G033082F03AtanDown) = N3.frac (563161350779074441) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082F03AtanDown ^ 2) = (q11EdgeS001G033082F03AtanDown * q11EdgeS001G033082F03AtanDown) := pow_two q11EdgeS001G033082F03AtanDown
  have hBridge10 : (q11EdgeS001G033082F03AtanDown ^ 2) = N3.frac (563161350779074441) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (563161350779074441 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (563161350779074441 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082F03AtanP0 * (q11EdgeS001G033082F03AtanDown ^ 2)) = N3.frac (563161350779074441) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (563161350779074441 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (563161350779074441 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082F03AtanP0 * (q11EdgeS001G033082F03AtanDown ^ 2)) = q11EdgeS001G033082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082F03AtanDown ^ 2) 0 q11EdgeS001G033082F03AtanP0 q11EdgeS001G033082F03AtanP1 q11EdgeS001G033082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_00369cb2e3111947 : q11EdgeS001G033082F03AtanP2 = N3.frac (317150707011311728495067684619462481) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS001G033082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F03AtanP2_exact : (q11EdgeS001G033082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G033082F03AtanP2 := by
  have hBridge1 : q11EdgeS001G033082F03AtanP2 = N3.frac (317150707011311728495067684619462481) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_00369cb2e3111947
  have hBridge2 : q11EdgeS001G033082F03AtanP1 = N3.frac (563161350779074441) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_d433880ea16b3ec0
  have hBridge3 : q11EdgeS001G033082F03AtanDown = N3.frac (750440771) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (750440771 : Int) * (750440771 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (563161350779074441 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS001G033082F03AtanDown * q11EdgeS001G033082F03AtanDown) = N3.frac (563161350779074441) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082F03AtanDown ^ 2) = (q11EdgeS001G033082F03AtanDown * q11EdgeS001G033082F03AtanDown) := pow_two q11EdgeS001G033082F03AtanDown
  have hBridge10 : (q11EdgeS001G033082F03AtanDown ^ 2) = N3.frac (563161350779074441) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (563161350779074441 : Int) * (563161350779074441 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (317150707011311728495067684619462481 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082F03AtanP1 * (q11EdgeS001G033082F03AtanDown ^ 2)) = N3.frac (317150707011311728495067684619462481) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (317150707011311728495067684619462481 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (317150707011311728495067684619462481 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082F03AtanP1 * (q11EdgeS001G033082F03AtanDown ^ 2)) = q11EdgeS001G033082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082F03AtanDown ^ 2) 1 q11EdgeS001G033082F03AtanP1 q11EdgeS001G033082F03AtanP2 q11EdgeS001G033082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3ec6f892ce80a38b : q11EdgeS001G033082F03AtanP3 = N3.frac (178607020561028788067708251165709354726381380105548121) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS001G033082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F03AtanP3_exact : (q11EdgeS001G033082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G033082F03AtanP3 := by
  have hBridge1 : q11EdgeS001G033082F03AtanP3 = N3.frac (178607020561028788067708251165709354726381380105548121) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_3ec6f892ce80a38b
  have hBridge2 : q11EdgeS001G033082F03AtanP2 = N3.frac (317150707011311728495067684619462481) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_00369cb2e3111947
  have hBridge3 : q11EdgeS001G033082F03AtanDown = N3.frac (750440771) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (750440771 : Int) * (750440771 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (563161350779074441 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS001G033082F03AtanDown * q11EdgeS001G033082F03AtanDown) = N3.frac (563161350779074441) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082F03AtanDown ^ 2) = (q11EdgeS001G033082F03AtanDown * q11EdgeS001G033082F03AtanDown) := pow_two q11EdgeS001G033082F03AtanDown
  have hBridge10 : (q11EdgeS001G033082F03AtanDown ^ 2) = N3.frac (563161350779074441) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (317150707011311728495067684619462481 : Int) * (563161350779074441 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (178607020561028788067708251165709354726381380105548121 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082F03AtanP2 * (q11EdgeS001G033082F03AtanDown ^ 2)) = N3.frac (178607020561028788067708251165709354726381380105548121) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (178607020561028788067708251165709354726381380105548121 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (178607020561028788067708251165709354726381380105548121 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082F03AtanP2 * (q11EdgeS001G033082F03AtanDown ^ 2)) = q11EdgeS001G033082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082F03AtanDown ^ 2) 2 q11EdgeS001G033082F03AtanP2 q11EdgeS001G033082F03AtanP3 q11EdgeS001G033082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5d219dc0992ab306 : q11EdgeS001G033082F03AtanP4 = N3.frac (100584570957774894379333479581377229843350432537029903970861773366675361) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS001G033082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F03AtanP4_exact : (q11EdgeS001G033082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G033082F03AtanP4 := by
  have hBridge1 : q11EdgeS001G033082F03AtanP4 = N3.frac (100584570957774894379333479581377229843350432537029903970861773366675361) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_5d219dc0992ab306
  have hBridge2 : q11EdgeS001G033082F03AtanP3 = N3.frac (178607020561028788067708251165709354726381380105548121) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_3ec6f892ce80a38b
  have hBridge3 : q11EdgeS001G033082F03AtanDown = N3.frac (750440771) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (750440771 : Int) * (750440771 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (563161350779074441 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS001G033082F03AtanDown * q11EdgeS001G033082F03AtanDown) = N3.frac (563161350779074441) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082F03AtanDown ^ 2) = (q11EdgeS001G033082F03AtanDown * q11EdgeS001G033082F03AtanDown) := pow_two q11EdgeS001G033082F03AtanDown
  have hBridge10 : (q11EdgeS001G033082F03AtanDown ^ 2) = N3.frac (563161350779074441) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (178607020561028788067708251165709354726381380105548121 : Int) * (563161350779074441 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (100584570957774894379333479581377229843350432537029903970861773366675361 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082F03AtanP3 * (q11EdgeS001G033082F03AtanDown ^ 2)) = N3.frac (100584570957774894379333479581377229843350432537029903970861773366675361) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (100584570957774894379333479581377229843350432537029903970861773366675361 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (100584570957774894379333479581377229843350432537029903970861773366675361 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082F03AtanP3 * (q11EdgeS001G033082F03AtanDown ^ 2)) = q11EdgeS001G033082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082F03AtanDown ^ 2) 3 q11EdgeS001G033082F03AtanP3 q11EdgeS001G033082F03AtanP4 q11EdgeS001G033082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_bc92c50a9939f537 : q11EdgeS001G033082F03AtanP5 = N3.frac (56645342848114170906926164903659108175287897460974441506495661188953757686408644899548201) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS001G033082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F03AtanP5_exact : (q11EdgeS001G033082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G033082F03AtanP5 := by
  have hBridge1 : q11EdgeS001G033082F03AtanP5 = N3.frac (56645342848114170906926164903659108175287897460974441506495661188953757686408644899548201) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_bc92c50a9939f537
  have hBridge2 : q11EdgeS001G033082F03AtanP4 = N3.frac (100584570957774894379333479581377229843350432537029903970861773366675361) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_5d219dc0992ab306
  have hBridge3 : q11EdgeS001G033082F03AtanDown = N3.frac (750440771) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (750440771 : Int) * (750440771 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (563161350779074441 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS001G033082F03AtanDown * q11EdgeS001G033082F03AtanDown) = N3.frac (563161350779074441) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082F03AtanDown ^ 2) = (q11EdgeS001G033082F03AtanDown * q11EdgeS001G033082F03AtanDown) := pow_two q11EdgeS001G033082F03AtanDown
  have hBridge10 : (q11EdgeS001G033082F03AtanDown ^ 2) = N3.frac (563161350779074441) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (100584570957774894379333479581377229843350432537029903970861773366675361 : Int) * (563161350779074441 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (56645342848114170906926164903659108175287897460974441506495661188953757686408644899548201 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082F03AtanP4 * (q11EdgeS001G033082F03AtanDown ^ 2)) = N3.frac (56645342848114170906926164903659108175287897460974441506495661188953757686408644899548201) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56645342848114170906926164903659108175287897460974441506495661188953757686408644899548201 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (56645342848114170906926164903659108175287897460974441506495661188953757686408644899548201 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082F03AtanP4 * (q11EdgeS001G033082F03AtanDown ^ 2)) = q11EdgeS001G033082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082F03AtanDown ^ 2) 4 q11EdgeS001G033082F03AtanP4 q11EdgeS001G033082F03AtanP5 q11EdgeS001G033082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_10bda6d143fb3865 : q11EdgeS001G033082F03AtanP6 = N3.frac (31900467793687760256723158980959248250383207529004887522768112656274108375960313257688447587914365846630641) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS001G033082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F03AtanP6_exact : (q11EdgeS001G033082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G033082F03AtanP6 := by
  have hBridge1 : q11EdgeS001G033082F03AtanP6 = N3.frac (31900467793687760256723158980959248250383207529004887522768112656274108375960313257688447587914365846630641) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_10bda6d143fb3865
  have hBridge2 : q11EdgeS001G033082F03AtanP5 = N3.frac (56645342848114170906926164903659108175287897460974441506495661188953757686408644899548201) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_bc92c50a9939f537
  have hBridge3 : q11EdgeS001G033082F03AtanDown = N3.frac (750440771) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (750440771 : Int) * (750440771 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (563161350779074441 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS001G033082F03AtanDown * q11EdgeS001G033082F03AtanDown) = N3.frac (563161350779074441) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082F03AtanDown ^ 2) = (q11EdgeS001G033082F03AtanDown * q11EdgeS001G033082F03AtanDown) := pow_two q11EdgeS001G033082F03AtanDown
  have hBridge10 : (q11EdgeS001G033082F03AtanDown ^ 2) = N3.frac (563161350779074441) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (56645342848114170906926164903659108175287897460974441506495661188953757686408644899548201 : Int) * (563161350779074441 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (31900467793687760256723158980959248250383207529004887522768112656274108375960313257688447587914365846630641 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082F03AtanP5 * (q11EdgeS001G033082F03AtanDown ^ 2)) = N3.frac (31900467793687760256723158980959248250383207529004887522768112656274108375960313257688447587914365846630641) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31900467793687760256723158980959248250383207529004887522768112656274108375960313257688447587914365846630641 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (31900467793687760256723158980959248250383207529004887522768112656274108375960313257688447587914365846630641 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082F03AtanP5 * (q11EdgeS001G033082F03AtanDown ^ 2)) = q11EdgeS001G033082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082F03AtanDown ^ 2) 5 q11EdgeS001G033082F03AtanP5 q11EdgeS001G033082F03AtanP6 q11EdgeS001G033082F03AtanP5_exact hBridge19
def q11EdgeS001G033082F03AtanSeries : QI := ⟨((91514971795121809866584209973767376852869141030989646392979022015440333592907457957478128545255712886109797775676799924457969309827543461589 : Rat) / (45045 * 2 ^ 455)), ((91514971798933299929362173858369617141672578085130109541582980067196379899050421763192608205708318810445944171619323531729664440474841518379 : Rat) / (45045 * 2 ^ 455))⟩
def q11EdgeS001G033082F03AtanShifted : QI := ⟨((91514971795121809866584209973767376852869141030989646392979022015440333592907457957478128545255712886109797775676799924457969309827543461589 : Rat) / (45045 * 2 ^ 455)), ((91514971798933299929362173858369617141672578085130109541582980067196379899050421763192608205708318810445944171619323531729664440474841518379 : Rat) / (45045 * 2 ^ 455))⟩
def q11EdgeS001G033082F03AtanPositive : QI := ⟨((123812544941543947099433517256899374522307208129972471875471175346695523868793470574818685985089586153681264075599849182416643903228868672767987984963505601 : Rat) / (859165191650390625 * 2 ^ 455)), ((123812544941616645503435360749399211104778517472299249682107570116568925533572866411836761805432911424836092012893082494758520995848383604393359580793107007 : Rat) / (859165191650390625 * 2 ^ 455))⟩
def q11EdgeS001G033082F03AtanValue : QI := ⟨((1703098538785 : Rat) / 1099511627776), ((1703098538787 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c7a322ec926133a5 : q11EdgeS001G033082F03AtanSeries.lo = N3.frac (91514971795121809866584209973767376852869141030989646392979022015440333592907457957478128545255712886109797775676799924457969309827543461589) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS001G033082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_466272c4eb63191d : q11EdgeS001G033082F03AtanSeries.hi = N3.frac (91514971798933299929362173858369617141672578085130109541582980067196379899050421763192608205708318810445944171619323531729664440474841518379) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS001G033082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F03AtanSeries_exact : atser q11EdgeS001G033082F03AtanRatio = q11EdgeS001G033082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G033082F03AtanRatio q11EdgeS001G033082F03AtanDown q11EdgeS001G033082F03AtanUp q11EdgeS001G033082F03AtanH0 q11EdgeS001G033082F03AtanP6 q11EdgeS001G033082F03AtanSeries
    q11EdgeS001G033082F03AtanDown_exact q11EdgeS001G033082F03AtanUp_exact q11EdgeS001G033082F03AtanH0_exact q11EdgeS001G033082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082F03AtanDown = N3.frac (750440771) (34359738368) := rfl
  have hBridge5 : q11EdgeS001G033082F03AtanUp = N3.frac (24014104673) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G033082F03AtanH0 = N3.frac (7945709454317091365112719063886977255572042991680917894671126547558806465650351783312430031361354741657774477) (((3465 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_de8faf8f9397d86d
  have hBridge7 : q11EdgeS001G033082F03AtanP6 = N3.frac (31900467793687760256723158980959248250383207529004887522768112656274108375960313257688447587914365846630641) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_10bda6d143fb3865
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt10 : (0 : Int) * 34359738368 ≤ (750440771 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 750440771 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G033082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (750440771 : Int) * (7945709454317091365112719063886977255572042991680917894671126547558806465650351783312430031361354741657774477 : Int) * (((3465 * 2 ^ 385 : Nat) : Int) : Int) = (5962784329039707322512631396209741468530947988722174610864696997788598891922435008690204926618369231934166096664001767 : Int) * 34359738368 * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G033082F03AtanDown * q11EdgeS001G033082F03AtanH0) = N3.frac (5962784329039707322512631396209741468530947988722174610864696997788598891922435008690204926618369231934166096664001767) (((3465 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (750440771 : Int) * (31900467793687760256723158980959248250383207529004887522768112656274108375960313257688447587914365846630641 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (23939411646355711740318485359226632576597975303519432655354382515989199876993215346501240285667546987921565984264211 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G033082F03AtanDown * q11EdgeS001G033082F03AtanP6) = N3.frac (23939411646355711740318485359226632576597975303519432655354382515989199876993215346501240285667546987921565984264211) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (23939411646355711740318485359226632576597975303519432655354382515989199876993215346501240285667546987921565984264211 : Int) * 1 * (((13 * 2 ^ 455 : Nat) : Int) : Int) = (23939411646355711740318485359226632576597975303519432655354382515989199876993215346501240285667546987921565984264211 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G033082F03AtanDown * q11EdgeS001G033082F03AtanP6) / (13 : Rat)) = N3.frac (23939411646355711740318485359226632576597975303519432655354382515989199876993215346501240285667546987921565984264211) (((13 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((5962784329039707322512631396209741468530947988722174610864696997788598891922435008690204926618369231934166096664001767 : Int) * ((13 * 2 ^ 455 : Nat) : Int) - (23939411646355711740318485359226632576597975303519432655354382515989199876993215346501240285667546987921565984264211 : Int) * ((3465 * 2 ^ 385 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (91514971795121809866584209973767376852869141030989646392979022015440333592907457957478128545255712886109797775676799924457969309827543461589 : Int) * ((3465 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G033082F03AtanDown * q11EdgeS001G033082F03AtanH0) - ((q11EdgeS001G033082F03AtanDown * q11EdgeS001G033082F03AtanP6) / (13 : Rat))) = N3.frac (91514971795121809866584209973767376852869141030989646392979022015440333592907457957478128545255712886109797775676799924457969309827543461589) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((5962784329039707322512631396209741468530947988722174610864696997788598891922435008690204926618369231934166096664001767 : Int) * ((13 * 2 ^ 455 : Nat) : Int) + (23939411646355711740318485359226632576597975303519432655354382515989199876993215346501240285667546987921565984264211 : Int) * ((3465 * 2 ^ 385 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (91514971795121809866750110096476621935229548134529086956734845984293723261209063828313933700403275868461051370856476025084265762098494443819 : Int) * ((3465 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G033082F03AtanDown * q11EdgeS001G033082F03AtanH0) + ((q11EdgeS001G033082F03AtanDown * q11EdgeS001G033082F03AtanP6) / (13 : Rat))) = N3.frac (91514971795121809866750110096476621935229548134529086956734845984293723261209063828313933700403275868461051370856476025084265762098494443819) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((24014104673 : Int) * 34359738368 - (750440771 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge43 : (q11EdgeS001G033082F03AtanUp - q11EdgeS001G033082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((91514971795121809866750110096476621935229548134529086956734845984293723261209063828313933700403275868461051370856476025084265762098494443819 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 455 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (91514971798933299929362173858369617141672578085130109541582980067196379899050421763192608205708318810445944171619323531729664440474841518379 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G033082F03AtanDown * q11EdgeS001G033082F03AtanH0) + ((q11EdgeS001G033082F03AtanDown * q11EdgeS001G033082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G033082F03AtanUp - q11EdgeS001G033082F03AtanDown)) = N3.frac (91514971798933299929362173858369617141672578085130109541582980067196379899050421763192608205708318810445944171619323531729664440474841518379) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G033082F03AtanSeries.lo = N3.frac (91514971795121809866584209973767376852869141030989646392979022015440333592907457957478128545255712886109797775676799924457969309827543461589) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_c7a322ec926133a5
  have hBridge52 : q11EdgeS001G033082F03AtanSeries.hi = N3.frac (91514971798933299929362173858369617141672578085130109541582980067196379899050421763192608205708318810445944171619323531729664440474841518379) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_466272c4eb63191d
  have hInt53 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (91514971795121809866584209973767376852869141030989646392979022015440333592907457957478128545255712886109797775676799924457969309827543461589 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (91514971795121809866584209973767376852869141030989646392979022015440333592907457957478128545255712886109797775676799924457969309827543461589 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G033082F03AtanDown * q11EdgeS001G033082F03AtanH0) - ((q11EdgeS001G033082F03AtanDown * q11EdgeS001G033082F03AtanP6) / (13 : Rat))) = q11EdgeS001G033082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (91514971798933299929362173858369617141672578085130109541582980067196379899050421763192608205708318810445944171619323531729664440474841518379 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (91514971798933299929362173858369617141672578085130109541582980067196379899050421763192608205708318810445944171619323531729664440474841518379 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G033082F03AtanDown * q11EdgeS001G033082F03AtanH0) + ((q11EdgeS001G033082F03AtanDown * q11EdgeS001G033082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G033082F03AtanUp - q11EdgeS001G033082F03AtanDown)) = q11EdgeS001G033082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_77c8220858ec80d1 : q11EdgeS001G033082F03AtanShifted.lo = N3.frac (91514971795121809866584209973767376852869141030989646392979022015440333592907457957478128545255712886109797775676799924457969309827543461589) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS001G033082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_deb190b8e7c8e298 : q11EdgeS001G033082F03AtanShifted.hi = N3.frac (91514971798933299929362173858369617141672578085130109541582980067196379899050421763192608205708318810445944171619323531729664440474841518379) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS001G033082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F03AtanShifted_exact : atanS q11EdgeS001G033082F03AtanReduced = q11EdgeS001G033082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G033082F03AtanReduced q11EdgeS001G033082F03AtanRatio q11EdgeS001G033082F03AtanIndex q11EdgeS001G033082F03AtanSeries q11EdgeS001G033082F03AtanShifted
    q11EdgeS001G033082F03AtanIndex_exact q11EdgeS001G033082F03AtanRatio_exact q11EdgeS001G033082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082F03AtanSeries.lo = N3.frac (91514971795121809866584209973767376852869141030989646392979022015440333592907457957478128545255712886109797775676799924457969309827543461589) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_c7a322ec926133a5
  have hBridge5 : q11EdgeS001G033082F03AtanSeries.hi = N3.frac (91514971798933299929362173858369617141672578085130109541582980067196379899050421763192608205708318810445944171619323531729664440474841518379) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_466272c4eb63191d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) + (91514971795121809866584209973767376852869141030989646392979022015440333592907457957478128545255712886109797775676799924457969309827543461589 : Int) * 1) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (91514971795121809866584209973767376852869141030989646392979022015440333592907457957478128545255712886109797775676799924457969309827543461589 : Int) * 1 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G033082F03AtanSeries.lo) = N3.frac (91514971795121809866584209973767376852869141030989646392979022015440333592907457957478128545255712886109797775676799924457969309827543461589) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) + (91514971798933299929362173858369617141672578085130109541582980067196379899050421763192608205708318810445944171619323531729664440474841518379 : Int) * 1) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (91514971798933299929362173858369617141672578085130109541582980067196379899050421763192608205708318810445944171619323531729664440474841518379 : Int) * 1 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G033082F03AtanSeries.hi) = N3.frac (91514971798933299929362173858369617141672578085130109541582980067196379899050421763192608205708318810445944171619323531729664440474841518379) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G033082F03AtanShifted.lo = N3.frac (91514971795121809866584209973767376852869141030989646392979022015440333592907457957478128545255712886109797775676799924457969309827543461589) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_77c8220858ec80d1
  have hBridge17 : q11EdgeS001G033082F03AtanShifted.hi = N3.frac (91514971798933299929362173858369617141672578085130109541582980067196379899050421763192608205708318810445944171619323531729664440474841518379) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_deb190b8e7c8e298
  have hInt18 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (91514971795121809866584209973767376852869141030989646392979022015440333592907457957478128545255712886109797775676799924457969309827543461589 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (91514971795121809866584209973767376852869141030989646392979022015440333592907457957478128545255712886109797775676799924457969309827543461589 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G033082F03AtanSeries.lo) = q11EdgeS001G033082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (91514971798933299929362173858369617141672578085130109541582980067196379899050421763192608205708318810445944171619323531729664440474841518379 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (91514971798933299929362173858369617141672578085130109541582980067196379899050421763192608205708318810445944171619323531729664440474841518379 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G033082F03AtanSeries.hi) = q11EdgeS001G033082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G033082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_997b78b69f21250c : q11EdgeS001G033082F03AtanPositive.lo = N3.frac (123812544941543947099433517256899374522307208129972471875471175346695523868793470574818685985089586153681264075599849182416643903228868672767987984963505601) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS001G033082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ecbdc5639c0beb53 : q11EdgeS001G033082F03AtanPositive.hi = N3.frac (123812544941616645503435360749399211104778517472299249682107570116568925533572866411836761805432911424836092012893082494758520995848383604393359580793107007) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS001G033082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F03AtanPositive_exact : atanP q11EdgeS001G033082F03AtanMagnitude = q11EdgeS001G033082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G033082F03AtanMagnitude q11EdgeS001G033082F03AtanReduced q11EdgeS001G033082F03AtanShifted q11EdgeS001G033082F03AtanPositive
    q11EdgeS001G033082F03AtanReduced_exact q11EdgeS001G033082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082F03AtanMagnitude = N3.frac (29585341377204333005829) (646164594050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (646164594050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 646164594049999999999 rfl
  have hInt7 : (1 : Int) * 646164594050000000000 < (29585341377204333005829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28939176783154333005828 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G033082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G033082F03AtanShifted.lo = N3.frac (91514971795121809866584209973767376852869141030989646392979022015440333592907457957478128545255712886109797775676799924457969309827543461589) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_77c8220858ec80d1
  have hBridge24 : q11EdgeS001G033082F03AtanShifted.hi = N3.frac (91514971798933299929362173858369617141672578085130109541582980067196379899050421763192608205708318810445944171619323531729664440474841518379) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_deb190b8e7c8e298
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) - (91514971798933299929362173858369617141672578085130109541582980067196379899050421763192608205708318810445944171619323531729664440474841518379 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) = (123812544941543947099433517256899374522307208129972471875471175346695523868793470574818685985089586153681264075599849182416643903228868672767987984963505601 : Int) * 100000000000000000000 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G033082F03AtanShifted.hi) = N3.frac (123812544941543947099433517256899374522307208129972471875471175346695523868793470574818685985089586153681264075599849182416643903228868672767987984963505601) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) - (91514971795121809866584209973767376852869141030989646392979022015440333592907457957478128545255712886109797775676799924457969309827543461589 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) = (123812544941616645503435360749399211104778517472299249682107570116568925533572866411836761805432911424836092012893082494758520995848383604393359580793107007 : Int) * 200000000000000000000 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G033082F03AtanShifted.lo) = N3.frac (123812544941616645503435360749399211104778517472299249682107570116568925533572866411836761805432911424836092012893082494758520995848383604393359580793107007) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G033082F03AtanPositive.lo = N3.frac (123812544941543947099433517256899374522307208129972471875471175346695523868793470574818685985089586153681264075599849182416643903228868672767987984963505601) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_997b78b69f21250c
  have hBridge46 : q11EdgeS001G033082F03AtanPositive.hi = N3.frac (123812544941616645503435360749399211104778517472299249682107570116568925533572866411836761805432911424836092012893082494758520995848383604393359580793107007) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_ecbdc5639c0beb53
  have hInt47 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (123812544941543947099433517256899374522307208129972471875471175346695523868793470574818685985089586153681264075599849182416643903228868672767987984963505601 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) = (123812544941543947099433517256899374522307208129972471875471175346695523868793470574818685985089586153681264075599849182416643903228868672767987984963505601 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G033082F03AtanShifted.hi) = q11EdgeS001G033082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (123812544941616645503435360749399211104778517472299249682107570116568925533572866411836761805432911424836092012893082494758520995848383604393359580793107007 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) = (123812544941616645503435360749399211104778517472299249682107570116568925533572866411836761805432911424836092012893082494758520995848383604393359580793107007 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G033082F03AtanShifted.lo) = q11EdgeS001G033082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G033082F03AtanValue_exact : atanI q11EdgeS001G033082F03AtanArgument = q11EdgeS001G033082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G033082F03AtanArgument q11EdgeS001G033082F03AtanMagnitude q11EdgeS001G033082F03AtanPositive q11EdgeS001G033082F03AtanValue
    q11EdgeS001G033082F03AtanMagnitude_exact q11EdgeS001G033082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082F03AtanArgument = N3.frac (29585341377204333005829) (646164594050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (646164594050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 646164594049999999999 rfl
  have hInt7 : (0 : Int) * 646164594050000000000 ≤ (29585341377204333005829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29585341377204333005829 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G033082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G033082F03AtanPositive.lo = N3.frac (123812544941543947099433517256899374522307208129972471875471175346695523868793470574818685985089586153681264075599849182416643903228868672767987984963505601) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_997b78b69f21250c
  have hBridge10 : q11EdgeS001G033082F03AtanPositive.hi = N3.frac (123812544941616645503435360749399211104778517472299249682107570116568925533572866411836761805432911424836092012893082494758520995848383604393359580793107007) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_ecbdc5639c0beb53
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1703098538785 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) ≤ (123812544941543947099433517256899374522307208129972471875471175346695523868793470574818685985089586153681264075599849182416643903228868672767987984963505601 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 64284849467706581993750805632471150321937064697425280937652834117371797551763865498632858056576961520605468369802722215676095993600560931634255310803173376 rfl
  have hInt13 : (123812544941543947099433517256899374522307208129972471875471175346695523868793470574818685985089586153681264075599849182416643903228868672767987984963505601 : Int) * 1099511627776 < ((1703098538785 : Int)+1) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 15647890610163565430063381199352981147691292461169059944621887616250997206702954462861956102118057548448603372761389075867034207475970268365744689196826623 rfl
  have hBridge14 : (rdn q11EdgeS001G033082F03AtanPositive.lo) = N3.frac (1703098538785) 1099511627776 := root129_rdn_cert (1703098538785 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1703098538787 : Int)-1) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) < (123812544941616645503435360749399211104778517472299249682107570116568925533572866411836761805432911424836092012893082494758520995848383604393359580793107007 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 64284849910620645513224787007669222652060189026684328843014902271610807498879588698214147961963387106034811310404123641542144087473694483114070347121426431 rfl
  have hInt17 : (123812544941616645503435360749399211104778517472299249682107570116568925533572866411836761805432911424836092012893082494758520995848383604393359580793107007 : Int) * 1099511627776 ≤ (1703098538787 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 15647890167249501910589399824154908817568168131910012039259819462011987259587231263280666196731631963019260432159987650000986113602836716885929652878573568 rfl
  have hBridge18 : (rup q11EdgeS001G033082F03AtanPositive.hi) = N3.frac (1703098538787) 1099511627776 := root129_rup_cert (1703098538787 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G033082F03AtanValue.lo = N3.frac (1703098538785) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G033082F03AtanValue.hi = N3.frac (1703098538787) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1703098538785 : Int) * 1099511627776 = (1703098538785 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G033082F03AtanPositive.lo) = q11EdgeS001G033082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1703098538787 : Int) * 1099511627776 = (1703098538787 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G033082F03AtanPositive.hi) = q11EdgeS001G033082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G033082F03 : EV := ⟨⟨((5244802701483 : Rat) / 1099511627776), ((2622401350745 : Rat) / 549755813888)⟩, ⟨((3903046077953 : Rat) / 2199023255552), ((3903046077955 : Rat) / 2199023255552)⟩, ⟨((1703098538785 : Rat) / 1099511627776), ((1703098538787 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G033082F03AtU_exact : edge q11EdgeS001G033082F03U q11EdgeS001G033082Y = q11EdgeS001G033082F03 := by
  refine q11Edge082_exact q11EdgeS001G033082F03U q11EdgeS001G033082Y q11EdgeS001G033082F03LogArgument q11EdgeS001G033082F03AtanArgument q11EdgeS001G033082F03LogValue q11EdgeS001G033082F03AtanValue q11EdgeS001G033082F03
    q11EdgeS001G033082F03LogArgument_exact q11EdgeS001G033082F03AtanArgument_exact q11EdgeS001G033082F03LogValue_exact q11EdgeS001G033082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082F03U = N3.frac (29585341377204333005829) (5015923749837104605000) := rfl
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
  have hInt18 : (0 : Int) * 5015923749837104605000 ≤ (29585341377204333005829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29585341377204333005829 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G033082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003184749967420921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003184749967420920 rfl
  have hInt22 : (0 : Int) * 1003184749967420921 ≤ (129232918810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129232918810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G033082F03LogValue.lo = N3.frac (3903046077953) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G033082F03LogValue.hi = N3.frac (3903046077955) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3903046077953 : Int) * (2199023255552 : Int) = (3903046077953 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F03LogValue.lo) = N3.frac (3903046077953) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3903046077955 : Int) * (2199023255552 : Int) = (3903046077955 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F03LogValue.hi) = N3.frac (3903046077955) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G033082F03AtanValue.lo = N3.frac (1703098538785) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G033082F03AtanValue.hi = N3.frac (1703098538787) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3903046077953 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1704022822401 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F03LogValue.lo) - (1 : Rat)) = N3.frac (1704022822401) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11030132973967385398172671016960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29585341377204333005829 : Int) * (1704022822401 : Int) * (11030132973967385398172671016960000 : Int) = (50414096915280815891479412564775429 : Int) * 5015923749837104605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G033082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F03LogValue.lo) - (1 : Rat))) = N3.frac (50414096915280815891479412564775429) (11030132973967385398172671016960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003184749967420921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8617291385912019842322399232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (129232918810000000 : Int) * (1703098538785 : Int) * (8617291385912019842322399232 : Int) = (1719503087408058914420703125 : Int) * 1003184749967420921 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G033082Y * q11EdgeS001G033082F03AtanValue.lo) = N3.frac (1719503087408058914420703125) (8617291385912019842322399232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11030132973967385398172671016960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8617291385912019842322399232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11030132973967385398172671016960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((50414096915280815891479412564775429 : Int) * 8617291385912019842322399232 + (1719503087408058914420703125 : Int) * 11030132973967385398172671016960000) * (11030132973967385398172671016960000 : Int) = (52615060867163131301937912564775429 : Int) * 11030132973967385398172671016960000 * 8617291385912019842322399232 := rfl
  have hBridge57 : ((q11EdgeS001G033082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082F03AtanValue.lo)) = N3.frac (52615060867163131301937912564775429) (11030132973967385398172671016960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3903046077955 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1704022822403 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F03LogValue.hi) - (1 : Rat)) = N3.frac (1704022822403) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11030132973967385398172671016960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29585341377204333005829 : Int) * (1704022822403 : Int) * (11030132973967385398172671016960000 : Int) = (50414096915339986574233821230787087 : Int) * 5015923749837104605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G033082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F03LogValue.hi) - (1 : Rat))) = N3.frac (50414096915339986574233821230787087) (11030132973967385398172671016960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003184749967420921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8617291385912019842322399232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (129232918810000000 : Int) * (1703098538787 : Int) * (8617291385912019842322399232 : Int) = (1719503087410078178777109375 : Int) * 1003184749967420921 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G033082Y * q11EdgeS001G033082F03AtanValue.hi) = N3.frac (1719503087410078178777109375) (8617291385912019842322399232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11030132973967385398172671016960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8617291385912019842322399232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11030132973967385398172671016960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((50414096915339986574233821230787087 : Int) * 8617291385912019842322399232 + (1719503087410078178777109375 : Int) * 11030132973967385398172671016960000) * (11030132973967385398172671016960000 : Int) = (52615060867224886643068521230787087 : Int) * 11030132973967385398172671016960000 * 8617291385912019842322399232 := rfl
  have hBridge77 : ((q11EdgeS001G033082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082F03AtanValue.hi)) = N3.frac (52615060867224886643068521230787087) (11030132973967385398172671016960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11030132973967385398172671016960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5244802701483 : Int) * 11030132973967385398172671016960000 ≤ (52615060867163131301937912564775429 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6992756456739825930170069527035904 rfl
  have hInt80 : (52615060867163131301937912564775429 : Int) * 1099511627776 < ((5244802701483 : Int)+1) * 11030132973967385398172671016960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4037376517227559468002601489924095 rfl
  have hBridge81 : (rdn ((q11EdgeS001G033082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082F03AtanValue.lo))) = N3.frac (5244802701483) 1099511627776 := root129_rdn_cert (5244802701483 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11030132973967385398172671016960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5244802701490 : Int)-1) * 11030132973967385398172671016960000 < (52615060867224886643068521230787087 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8712674263313212125264056797888511 rfl
  have hInt84 : (52615060867224886643068521230787087 : Int) * 1099511627776 ≤ (5244802701490 : Int) * 11030132973967385398172671016960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2317458710654173272908614219071488 rfl
  have hBridge85 : (rup ((q11EdgeS001G033082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082F03AtanValue.hi))) = N3.frac (5244802701490) 1099511627776 := root129_rup_cert (5244802701490 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G033082F03.g.lo = N3.frac (5244802701483) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5244802701483 : Int) * 1099511627776 = (5244802701483 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G033082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082F03AtanValue.lo))) = q11EdgeS001G033082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G033082F03.g.hi = N3.frac (2622401350745) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5244802701490 : Int) * 549755813888 = (2622401350745 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G033082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082F03AtanValue.hi))) = q11EdgeS001G033082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G033082F03.l.lo = N3.frac (3903046077953) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3903046077953 : Int) * 2199023255552 = (3903046077953 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F03LogValue.lo) = q11EdgeS001G033082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G033082F03.l.hi = N3.frac (3903046077955) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3903046077955 : Int) * 2199023255552 = (3903046077955 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F03LogValue.hi) = q11EdgeS001G033082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G033082F03.a.lo = N3.frac (1703098538785) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1703098538785 : Int) * 1099511627776 = (1703098538785 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G033082F03AtanValue.lo = q11EdgeS001G033082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G033082F03.a.hi = N3.frac (1703098538787) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1703098538787 : Int) * 1099511627776 = (1703098538787 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G033082F03AtanValue.hi = q11EdgeS001G033082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G033082F03_exact : edge (q11EdgeS001G033082X + frequencyEdge 3) q11EdgeS001G033082Y = q11EdgeS001G033082F03 := by
  rw [q11EdgeS001G033082F03U_exact]
  exact q11EdgeS001G033082F03AtU_exact

end Li2Lean.P0.Q11Data
end
