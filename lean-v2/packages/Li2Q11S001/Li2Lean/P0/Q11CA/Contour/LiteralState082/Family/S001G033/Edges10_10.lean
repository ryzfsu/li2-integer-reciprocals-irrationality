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
def q11EdgeS001G033082F01U : Rat := ((19553493877530123795829 : Rat) / 5015923749837104605000)
def q11EdgeS001G033082F01LogArgument : Rat := ((382756651501211837216272230516970147277797241 : Rat) / 25159491064179920738934272409712206025000000)
def q11EdgeS001G033082F01AtanArgument : Rat := ((19553493877530123795829 : Rat) / 646164594050000000000)
theorem q11EdgeS001G033082F01U_exact : q11EdgeS001G033082X + frequencyEdge 1 = q11EdgeS001G033082F01U := by
  have hBridge1 : q11EdgeS001G033082X = N3.frac (12029608252774466888329) (5015923749837104605000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029608252774466888329 : Int) * 2 + (3 : Int) * 5015923749837104605000) * (5015923749837104605000 : Int) = (19553493877530123795829 : Int) * 5015923749837104605000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G033082X + frequencyEdge 1) = N3.frac (19553493877530123795829) (5015923749837104605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G033082F01U = N3.frac (19553493877530123795829) (5015923749837104605000) := rfl
  have hInt9 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19553493877530123795829 : Int) * 5015923749837104605000 = (19553493877530123795829 : Int) * 5015923749837104605000 := rfl
  have hBridge12 : (q11EdgeS001G033082X + frequencyEdge 1) = q11EdgeS001G033082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G033082F01LogArgument_exact : q11EdgeS001G033082F01U ^ 2 + q11EdgeS001G033082Y ^ 2 = q11EdgeS001G033082F01LogArgument := by
  have hBridge1 : q11EdgeS001G033082F01U = N3.frac (19553493877530123795829) (5015923749837104605000) := rfl
  have hInt2 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19553493877530123795829 : Int) * (19553493877530123795829 : Int) * (25159491064179920738934272409712206025000000 : Int) = (382339122818608035920869730516970147277797241 : Int) * 5015923749837104605000 * 5015923749837104605000 := rfl
  have hBridge6 : (q11EdgeS001G033082F01U * q11EdgeS001G033082F01U) = N3.frac (382339122818608035920869730516970147277797241) (25159491064179920738934272409712206025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F01U ^ 2) = (q11EdgeS001G033082F01U * q11EdgeS001G033082F01U) := pow_two q11EdgeS001G033082F01U
  have hBridge8 : (q11EdgeS001G033082F01U ^ 2) = N3.frac (382339122818608035920869730516970147277797241) (25159491064179920738934272409712206025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((382339122818608035920869730516970147277797241 : Int) * 1006379642567196829557370896388488241 + (16701147304152051816100000000000000 : Int) * 25159491064179920738934272409712206025000000) * (25159491064179920738934272409712206025000000 : Int) = (382756651501211837216272230516970147277797241 : Int) * 25159491064179920738934272409712206025000000 * 1006379642567196829557370896388488241 := rfl
  have hBridge21 : ((q11EdgeS001G033082F01U ^ 2) + (q11EdgeS001G033082Y ^ 2)) = N3.frac (382756651501211837216272230516970147277797241) (25159491064179920738934272409712206025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G033082F01LogArgument = N3.frac (382756651501211837216272230516970147277797241) (25159491064179920738934272409712206025000000) := rfl
  have hInt23 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (382756651501211837216272230516970147277797241 : Int) * 25159491064179920738934272409712206025000000 = (382756651501211837216272230516970147277797241 : Int) * 25159491064179920738934272409712206025000000 := rfl
  have hBridge26 : ((q11EdgeS001G033082F01U ^ 2) + (q11EdgeS001G033082Y ^ 2)) = q11EdgeS001G033082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G033082F01AtanArgument_exact : q11EdgeS001G033082F01U / q11EdgeS001G033082Y = q11EdgeS001G033082F01AtanArgument := by
  have hBridge1 : q11EdgeS001G033082F01U = N3.frac (19553493877530123795829) (5015923749837104605000) := rfl
  have hBridge2 : q11EdgeS001G033082Y = N3.frac (129232918810000000) (1003184749967420921) := rfl
  have hInt3 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003184749967420921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (129232918810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19553493877530123795829 : Int) * 1003184749967420921 * (646164594050000000000 : Int) = (19553493877530123795829 : Int) * 5015923749837104605000 * (129232918810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G033082F01U / q11EdgeS001G033082Y) = N3.frac (19553493877530123795829) (646164594050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G033082F01AtanArgument = N3.frac (19553493877530123795829) (646164594050000000000) := rfl
  have hInt10 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19553493877530123795829 : Int) * 646164594050000000000 = (19553493877530123795829 : Int) * 646164594050000000000 := rfl
  have hBridge13 : (q11EdgeS001G033082F01U / q11EdgeS001G033082Y) = q11EdgeS001G033082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G033082F01LogK : Int := 4
def q11EdgeS001G033082F01LogDown : Rat := ((1045443913841 : Rat) / 1099511627776)
def q11EdgeS001G033082F01LogUp : Rat := ((522721956921 : Rat) / 549755813888)
def q11EdgeS001G033082F01LogY : Rat := ((-54067713935 : Rat) / 2144955541617)
theorem q11EdgeS001G033082F01LogK_exact : logRed q11EdgeS001G033082F01LogArgument = q11EdgeS001G033082F01LogK := by
  have hBridge1 : q11EdgeS001G033082F01LogArgument = N3.frac (382756651501211837216272230516970147277797241) (25159491064179920738934272409712206025000000) := rfl
  have hInt2 : (25159491064179920738934272409712206025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (6705563387009060596331253849506312161756361 : Int) * 382756651501211837216272230516970147277797241 + (-102013152090140323975820530720966495251978312 : Int) * 25159491064179920738934272409712206025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G033082F01LogArgument.num = (382756651501211837216272230516970147277797241 : Int) ∧ q11EdgeS001G033082F01LogArgument.den = (25159491064179920738934272409712206025000000 : Nat) := N3.canonical hInt2 (6705563387009060596331253849506312161756361) (-102013152090140323975820530720966495251978312) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 382756651501211837216272230516970147277797241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (382756651501211837216272230516970147277797241 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 382756651501211837216272230516970147277797241 = 148 := N3.log2 hInt5 hInt6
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
  have hInt21 : (382756651501211837216272230516970147277797241 : Int) * 1 * (402551857026878731822948358555395296400000000 : Int) = (382756651501211837216272230516970147277797241 : Int) * 25159491064179920738934272409712206025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G033082F01LogArgument / pow2z (4 : Int)) = N3.frac (382756651501211837216272230516970147277797241) (402551857026878731822948358555395296400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (402551857026878731822948358555395296400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 402551857026878731822948358555395296399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (382756651501211837216272230516970147277797241 : Int) * 3 ≤ (4 : Int) * 402551857026878731822948358555395296400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 461937473603879415642976742670670743766608277 rfl
  have hBridge42 : (q11EdgeS001G033082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (402551857026878731822948358555395296400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 402551857026878731822948358555395296399999999 rfl
  have hInt45 : (2 : Int) * 402551857026878731822948358555395296400000000 ≤ (382756651501211837216272230516970147277797241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 343166240449878048002919974440119849033391723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G033082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G033082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G033082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 382756651501211837216272230516970147277797241 : Int) - (Nat.log2 25159491064179920738934272409712206025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G033082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS001G033082F01LogDown_exact : rdn (q11EdgeS001G033082F01LogArgument / pow2z q11EdgeS001G033082F01LogK) = q11EdgeS001G033082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G033082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G033082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G033082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082F01LogArgument = N3.frac (382756651501211837216272230516970147277797241) (25159491064179920738934272409712206025000000) := rfl
  have hInt10 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (402551857026878731822948358555395296400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (382756651501211837216272230516970147277797241 : Int) * 1 * (402551857026878731822948358555395296400000000 : Int) = (382756651501211837216272230516970147277797241 : Int) * 25159491064179920738934272409712206025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082F01LogArgument / pow2z q11EdgeS001G033082F01LogK) = N3.frac (382756651501211837216272230516970147277797241) (402551857026878731822948358555395296400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (402551857026878731822948358555395296400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1045443913841 : Int) * 402551857026878731822948358555395296400000000 ≤ (382756651501211837216272230516970147277797241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45821841197248102281093149711042243191766016 rfl
  have hInt18 : (382756651501211837216272230516970147277797241 : Int) * 1099511627776 < ((1045443913841 : Int)+1) * 402551857026878731822948358555395296400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 356730015829630629541855208844353053208233983 rfl
  have hBridge19 : (rdn (q11EdgeS001G033082F01LogArgument / pow2z q11EdgeS001G033082F01LogK)) = N3.frac (1045443913841) 1099511627776 := root129_rdn_cert (1045443913841 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G033082F01LogDown = N3.frac (1045443913841) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1045443913841 : Int) * 1099511627776 = (1045443913841 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G033082F01LogArgument / pow2z q11EdgeS001G033082F01LogK)) = q11EdgeS001G033082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G033082F01LogUp_exact : rup (q11EdgeS001G033082F01LogArgument / pow2z q11EdgeS001G033082F01LogK) = q11EdgeS001G033082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G033082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G033082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G033082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082F01LogArgument = N3.frac (382756651501211837216272230516970147277797241) (25159491064179920738934272409712206025000000) := rfl
  have hInt10 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (402551857026878731822948358555395296400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (382756651501211837216272230516970147277797241 : Int) * 1 * (402551857026878731822948358555395296400000000 : Int) = (382756651501211837216272230516970147277797241 : Int) * 25159491064179920738934272409712206025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082F01LogArgument / pow2z q11EdgeS001G033082F01LogK) = N3.frac (382756651501211837216272230516970147277797241) (402551857026878731822948358555395296400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (402551857026878731822948358555395296400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1045443913842 : Int)-1) * 402551857026878731822948358555395296400000000 < (382756651501211837216272230516970147277797241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45821841197248102281093149711042243191766015 rfl
  have hInt18 : (382756651501211837216272230516970147277797241 : Int) * 1099511627776 ≤ (1045443913842 : Int) * 402551857026878731822948358555395296400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 356730015829630629541855208844353053208233984 rfl
  have hBridge19 : (rup (q11EdgeS001G033082F01LogArgument / pow2z q11EdgeS001G033082F01LogK)) = N3.frac (1045443913842) 1099511627776 := root129_rup_cert (1045443913842 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G033082F01LogUp = N3.frac (522721956921) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1045443913842 : Int) * 549755813888 = (522721956921 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G033082F01LogArgument / pow2z q11EdgeS001G033082F01LogK)) = q11EdgeS001G033082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G033082F01LogY_exact : logCoordinate q11EdgeS001G033082F01LogDown = q11EdgeS001G033082F01LogY := by
  have hBridge1 : q11EdgeS001G033082F01LogDown = N3.frac (1045443913841) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1045443913841 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-54067713935 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G033082F01LogDown - (1 : Rat)) = N3.frac (-54067713935) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1045443913841 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2144955541617 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G033082F01LogDown + (1 : Rat)) = N3.frac (2144955541617) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2144955541617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2144955541617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-54067713935 : Int) * 1099511627776 * (2144955541617 : Int) = (-54067713935 : Int) * 1099511627776 * (2144955541617 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G033082F01LogDown - (1 : Rat)) / (q11EdgeS001G033082F01LogDown + (1 : Rat))) = N3.frac (-54067713935) (2144955541617) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G033082F01LogDown = ((q11EdgeS001G033082F01LogDown - (1 : Rat)) / (q11EdgeS001G033082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G033082F01LogDown = N3.frac (-54067713935) (2144955541617) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G033082F01LogY = N3.frac (-54067713935) (2144955541617) := rfl
  have hInt23 : (2144955541617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2144955541617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-54067713935 : Int) * 2144955541617 = (-54067713935 : Int) * 2144955541617 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G033082F01LogDown = q11EdgeS001G033082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G033082F01LogH0 : Rat := ((22681284313142326399846336885414699361244057110956323908266004364106262429837463840745664369687643454140774137071229228501764 : Rat) / 22676479689032331502161967163518039356517962876262350395913172306027859456351644120776878711393389866891148389194119523376939)
def q11EdgeS001G033082F01LogH1 : Rat := ((1643551819965510231874436649299385187978896880680082751947213784909665283286380469302873733098395897 : Rat) / 4928775593965838849945689667207438743244110169773926752311066093918926886126331897571218300092570251)
def q11EdgeS001G033082F01LogH2 : Rat := ((1071765102724141366408442129657780724855408538119107641420775704050408039584 : Rat) / 5356393317835558224125698978743013393364599409964175377022831409099831462295)
def q11EdgeS001G033082F01LogH3 : Rat := ((33279937973734080618230642631916735442283928553233 : Rat) / 232844436338135911555702133367009488355319449113931)
def q11EdgeS001G033082F01LogH4 : Rat := ((5626165209984407660819956 : Rat) / 50609177030648256008721579)
def q11EdgeS001G033082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G033082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G033082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G033082F01LogP1 : Rat := ((2923317690156993184225 : Rat) / 4600834275513477818974689)
def q11EdgeS001G033082F01LogP2 : Rat := ((8545786317584818005333389740393104788850625 : Rat) / 21167676030739628323245648487909953486847222646721)
def q11EdgeS001G033082F01LogP3 : Rat := ((24982048318497286756125690265930072671328006454092005896631390625 : Rat) / 97388969415191967711376345068054788970265443817530461400415116529087844769)
def q11EdgeS001G033082F01LogP4 : Rat := ((73030463785819883905168642232721278882253166199538769317856110910192294465308562890625 : Rat) / 448070508542348986358699060655221703931282742706720613846460553992629716920575627051928936372051841)
def q11EdgeS001G033082F01LogP5 : Rat := ((213491246705456922828890186248787464475648834868260927591971735019915097714291464521809232741607889150390625 : Rat) / 2061498153548393772923815196683458123319814806932940945083015664184350859668331283706988973763035442444649853563101774852449)
def q11EdgeS001G033082F01LogP6 : Rat := ((624102738187733112663114247526952701113961265291572169724299566374526111673241219031930957183886989803005133636756904121337890625 : Rat) / 9484611363753196517368833686376758944862584174486418864677315951299997342714994386010963633854318991822118900538112165997014772672203890305440663361)
theorem q11EdgeS001G033082F01LogH6_exact : hsum (q11EdgeS001G033082F01LogY ^ 2) 6 0 = q11EdgeS001G033082F01LogH6 := by
  have hBridge1 : q11EdgeS001G033082F01LogY = N3.frac (-54067713935) (2144955541617) := rfl
  have hInt2 : (2144955541617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2144955541617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4600834275513477818974689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54067713935 : Int) * (-54067713935 : Int) * (4600834275513477818974689 : Int) = (2923317690156993184225 : Int) * 2144955541617 * 2144955541617 := rfl
  have hBridge6 : (q11EdgeS001G033082F01LogY * q11EdgeS001G033082F01LogY) = N3.frac (2923317690156993184225) (4600834275513477818974689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F01LogY ^ 2) = (q11EdgeS001G033082F01LogY * q11EdgeS001G033082F01LogY) := pow_two q11EdgeS001G033082F01LogY
  have hBridge8 : (q11EdgeS001G033082F01LogY ^ 2) = N3.frac (2923317690156993184225) (4600834275513477818974689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G033082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G033082F01LogH5_exact : hsum (q11EdgeS001G033082F01LogY ^ 2) 5 1 = q11EdgeS001G033082F01LogH5 := by
  have hBridge1 : q11EdgeS001G033082F01LogY = N3.frac (-54067713935) (2144955541617) := rfl
  have hInt2 : (2144955541617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2144955541617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4600834275513477818974689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54067713935 : Int) * (-54067713935 : Int) * (4600834275513477818974689 : Int) = (2923317690156993184225 : Int) * 2144955541617 * 2144955541617 := rfl
  have hBridge6 : (q11EdgeS001G033082F01LogY * q11EdgeS001G033082F01LogY) = N3.frac (2923317690156993184225) (4600834275513477818974689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F01LogY ^ 2) = (q11EdgeS001G033082F01LogY * q11EdgeS001G033082F01LogY) := pow_two q11EdgeS001G033082F01LogY
  have hBridge8 : (q11EdgeS001G033082F01LogY ^ 2) = N3.frac (2923317690156993184225) (4600834275513477818974689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4600834275513477818974689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2923317690156993184225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4600834275513477818974689 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G033082F01LogY ^ 2) * q11EdgeS001G033082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G033082F01LogY ^ 2) * q11EdgeS001G033082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G033082F01LogY ^ 2) * q11EdgeS001G033082F01LogH6)) = q11EdgeS001G033082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082F01LogY ^ 2) 5 0 q11EdgeS001G033082F01LogH6 q11EdgeS001G033082F01LogH5 q11EdgeS001G033082F01LogH6_exact hBridge32
theorem q11EdgeS001G033082F01LogH4_exact : hsum (q11EdgeS001G033082F01LogY ^ 2) 4 2 = q11EdgeS001G033082F01LogH4 := by
  have hBridge1 : q11EdgeS001G033082F01LogY = N3.frac (-54067713935) (2144955541617) := rfl
  have hInt2 : (2144955541617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2144955541617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4600834275513477818974689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54067713935 : Int) * (-54067713935 : Int) * (4600834275513477818974689 : Int) = (2923317690156993184225 : Int) * 2144955541617 * 2144955541617 := rfl
  have hBridge6 : (q11EdgeS001G033082F01LogY * q11EdgeS001G033082F01LogY) = N3.frac (2923317690156993184225) (4600834275513477818974689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F01LogY ^ 2) = (q11EdgeS001G033082F01LogY * q11EdgeS001G033082F01LogY) := pow_two q11EdgeS001G033082F01LogY
  have hBridge8 : (q11EdgeS001G033082F01LogY ^ 2) = N3.frac (2923317690156993184225) (4600834275513477818974689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082F01LogH4 = N3.frac (5626165209984407660819956) (50609177030648256008721579) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4600834275513477818974689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50609177030648256008721579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2923317690156993184225 : Int) * (1 : Int) * (50609177030648256008721579 : Int) = (2923317690156993184225 : Int) * 4600834275513477818974689 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G033082F01LogY ^ 2) * q11EdgeS001G033082F01LogH5) = N3.frac (2923317690156993184225) (50609177030648256008721579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50609177030648256008721579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (50609177030648256008721579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50609177030648256008721579 + (2923317690156993184225 : Int) * 9) * (50609177030648256008721579 : Int) = (5626165209984407660819956 : Int) * 9 * 50609177030648256008721579 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G033082F01LogY ^ 2) * q11EdgeS001G033082F01LogH5)) = N3.frac (5626165209984407660819956) (50609177030648256008721579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (50609177030648256008721579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50609177030648256008721579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5626165209984407660819956 : Int) * 50609177030648256008721579 = (5626165209984407660819956 : Int) * 50609177030648256008721579 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G033082F01LogY ^ 2) * q11EdgeS001G033082F01LogH5)) = q11EdgeS001G033082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082F01LogY ^ 2) 4 1 q11EdgeS001G033082F01LogH5 q11EdgeS001G033082F01LogH4 q11EdgeS001G033082F01LogH5_exact hBridge32
theorem q11EdgeS001G033082F01LogH3_exact : hsum (q11EdgeS001G033082F01LogY ^ 2) 3 3 = q11EdgeS001G033082F01LogH3 := by
  have hBridge1 : q11EdgeS001G033082F01LogY = N3.frac (-54067713935) (2144955541617) := rfl
  have hInt2 : (2144955541617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2144955541617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4600834275513477818974689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54067713935 : Int) * (-54067713935 : Int) * (4600834275513477818974689 : Int) = (2923317690156993184225 : Int) * 2144955541617 * 2144955541617 := rfl
  have hBridge6 : (q11EdgeS001G033082F01LogY * q11EdgeS001G033082F01LogY) = N3.frac (2923317690156993184225) (4600834275513477818974689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F01LogY ^ 2) = (q11EdgeS001G033082F01LogY * q11EdgeS001G033082F01LogY) := pow_two q11EdgeS001G033082F01LogY
  have hBridge8 : (q11EdgeS001G033082F01LogY ^ 2) = N3.frac (2923317690156993184225) (4600834275513477818974689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082F01LogH3 = N3.frac (33279937973734080618230642631916735442283928553233) (232844436338135911555702133367009488355319449113931) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082F01LogH4 = N3.frac (5626165209984407660819956) (50609177030648256008721579) := rfl
  have hInt19 : (4600834275513477818974689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (50609177030648256008721579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (232844436338135911555702133367009488355319449113931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2923317690156993184225 : Int) * (5626165209984407660819956 : Int) * (232844436338135911555702133367009488355319449113931 : Int) = (16447068286093253130337865201094248666864394100 : Int) * 4600834275513477818974689 * 50609177030648256008721579 := rfl
  have hBridge23 : ((q11EdgeS001G033082F01LogY ^ 2) * q11EdgeS001G033082F01LogH4) = N3.frac (16447068286093253130337865201094248666864394100) (232844436338135911555702133367009488355319449113931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (232844436338135911555702133367009488355319449113931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (232844436338135911555702133367009488355319449113931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 232844436338135911555702133367009488355319449113931 + (16447068286093253130337865201094248666864394100 : Int) * 7) * (232844436338135911555702133367009488355319449113931 : Int) = (33279937973734080618230642631916735442283928553233 : Int) * 7 * 232844436338135911555702133367009488355319449113931 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G033082F01LogY ^ 2) * q11EdgeS001G033082F01LogH4)) = N3.frac (33279937973734080618230642631916735442283928553233) (232844436338135911555702133367009488355319449113931) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (232844436338135911555702133367009488355319449113931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (232844436338135911555702133367009488355319449113931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33279937973734080618230642631916735442283928553233 : Int) * 232844436338135911555702133367009488355319449113931 = (33279937973734080618230642631916735442283928553233 : Int) * 232844436338135911555702133367009488355319449113931 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G033082F01LogY ^ 2) * q11EdgeS001G033082F01LogH4)) = q11EdgeS001G033082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082F01LogY ^ 2) 3 2 q11EdgeS001G033082F01LogH4 q11EdgeS001G033082F01LogH3 q11EdgeS001G033082F01LogH4_exact hBridge32
theorem q11EdgeS001G033082F01LogH2_exact : hsum (q11EdgeS001G033082F01LogY ^ 2) 2 4 = q11EdgeS001G033082F01LogH2 := by
  have hBridge1 : q11EdgeS001G033082F01LogY = N3.frac (-54067713935) (2144955541617) := rfl
  have hInt2 : (2144955541617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2144955541617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4600834275513477818974689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54067713935 : Int) * (-54067713935 : Int) * (4600834275513477818974689 : Int) = (2923317690156993184225 : Int) * 2144955541617 * 2144955541617 := rfl
  have hBridge6 : (q11EdgeS001G033082F01LogY * q11EdgeS001G033082F01LogY) = N3.frac (2923317690156993184225) (4600834275513477818974689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F01LogY ^ 2) = (q11EdgeS001G033082F01LogY * q11EdgeS001G033082F01LogY) := pow_two q11EdgeS001G033082F01LogY
  have hBridge8 : (q11EdgeS001G033082F01LogY ^ 2) = N3.frac (2923317690156993184225) (4600834275513477818974689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082F01LogH2 = N3.frac (1071765102724141366408442129657780724855408538119107641420775704050408039584) (5356393317835558224125698978743013393364599409964175377022831409099831462295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082F01LogH3 = N3.frac (33279937973734080618230642631916735442283928553233) (232844436338135911555702133367009488355319449113931) := rfl
  have hInt19 : (4600834275513477818974689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (232844436338135911555702133367009488355319449113931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1071278663567111644825139795748602678672919881992835075404566281819966292459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2923317690156993184225 : Int) * (33279937973734080618230642631916735442283928553233 : Int) * (1071278663567111644825139795748602678672919881992835075404566281819966292459 : Int) = (97287831405944316660466781835609236497731225254513203241884446088349425 : Int) * 4600834275513477818974689 * 232844436338135911555702133367009488355319449113931 := rfl
  have hBridge23 : ((q11EdgeS001G033082F01LogY ^ 2) * q11EdgeS001G033082F01LogH3) = N3.frac (97287831405944316660466781835609236497731225254513203241884446088349425) (1071278663567111644825139795748602678672919881992835075404566281819966292459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1071278663567111644825139795748602678672919881992835075404566281819966292459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5356393317835558224125698978743013393364599409964175377022831409099831462295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1071278663567111644825139795748602678672919881992835075404566281819966292459 + (97287831405944316660466781835609236497731225254513203241884446088349425 : Int) * 5) * (5356393317835558224125698978743013393364599409964175377022831409099831462295 : Int) = (1071765102724141366408442129657780724855408538119107641420775704050408039584 : Int) * 5 * 1071278663567111644825139795748602678672919881992835075404566281819966292459 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G033082F01LogY ^ 2) * q11EdgeS001G033082F01LogH3)) = N3.frac (1071765102724141366408442129657780724855408538119107641420775704050408039584) (5356393317835558224125698978743013393364599409964175377022831409099831462295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5356393317835558224125698978743013393364599409964175377022831409099831462295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5356393317835558224125698978743013393364599409964175377022831409099831462295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1071765102724141366408442129657780724855408538119107641420775704050408039584 : Int) * 5356393317835558224125698978743013393364599409964175377022831409099831462295 = (1071765102724141366408442129657780724855408538119107641420775704050408039584 : Int) * 5356393317835558224125698978743013393364599409964175377022831409099831462295 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G033082F01LogY ^ 2) * q11EdgeS001G033082F01LogH3)) = q11EdgeS001G033082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082F01LogY ^ 2) 2 3 q11EdgeS001G033082F01LogH3 q11EdgeS001G033082F01LogH2 q11EdgeS001G033082F01LogH3_exact hBridge32
theorem q11EdgeS001G033082F01LogH1_exact : hsum (q11EdgeS001G033082F01LogY ^ 2) 1 5 = q11EdgeS001G033082F01LogH1 := by
  have hBridge1 : q11EdgeS001G033082F01LogY = N3.frac (-54067713935) (2144955541617) := rfl
  have hInt2 : (2144955541617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2144955541617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4600834275513477818974689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54067713935 : Int) * (-54067713935 : Int) * (4600834275513477818974689 : Int) = (2923317690156993184225 : Int) * 2144955541617 * 2144955541617 := rfl
  have hBridge6 : (q11EdgeS001G033082F01LogY * q11EdgeS001G033082F01LogY) = N3.frac (2923317690156993184225) (4600834275513477818974689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F01LogY ^ 2) = (q11EdgeS001G033082F01LogY * q11EdgeS001G033082F01LogY) := pow_two q11EdgeS001G033082F01LogY
  have hBridge8 : (q11EdgeS001G033082F01LogY ^ 2) = N3.frac (2923317690156993184225) (4600834275513477818974689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082F01LogH1 = N3.frac (1643551819965510231874436649299385187978896880680082751947213784909665283286380469302873733098395897) (4928775593965838849945689667207438743244110169773926752311066093918926886126331897571218300092570251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082F01LogH2 = N3.frac (1071765102724141366408442129657780724855408538119107641420775704050408039584) (5356393317835558224125698978743013393364599409964175377022831409099831462295) := rfl
  have hInt19 : (4600834275513477818974689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5356393317835558224125698978743013393364599409964175377022831409099831462295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4928775593965838849945689667207438743244110169773926752311066093918926886126331897571218300092570251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2923317690156993184225 : Int) * (1071765102724141366408442129657780724855408538119107641420775704050408039584 : Int) * (4928775593965838849945689667207438743244110169773926752311066093918926886126331897571218300092570251 : Int) = (626621976897281892540093563572273564193490755440501176858420270022987910936503445800966400872480 : Int) * 4600834275513477818974689 * 5356393317835558224125698978743013393364599409964175377022831409099831462295 := rfl
  have hBridge23 : ((q11EdgeS001G033082F01LogY ^ 2) * q11EdgeS001G033082F01LogH2) = N3.frac (626621976897281892540093563572273564193490755440501176858420270022987910936503445800966400872480) (4928775593965838849945689667207438743244110169773926752311066093918926886126331897571218300092570251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4928775593965838849945689667207438743244110169773926752311066093918926886126331897571218300092570251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4928775593965838849945689667207438743244110169773926752311066093918926886126331897571218300092570251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4928775593965838849945689667207438743244110169773926752311066093918926886126331897571218300092570251 + (626621976897281892540093563572273564193490755440501176858420270022987910936503445800966400872480 : Int) * 3) * (4928775593965838849945689667207438743244110169773926752311066093918926886126331897571218300092570251 : Int) = (1643551819965510231874436649299385187978896880680082751947213784909665283286380469302873733098395897 : Int) * 3 * 4928775593965838849945689667207438743244110169773926752311066093918926886126331897571218300092570251 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G033082F01LogY ^ 2) * q11EdgeS001G033082F01LogH2)) = N3.frac (1643551819965510231874436649299385187978896880680082751947213784909665283286380469302873733098395897) (4928775593965838849945689667207438743244110169773926752311066093918926886126331897571218300092570251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4928775593965838849945689667207438743244110169773926752311066093918926886126331897571218300092570251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4928775593965838849945689667207438743244110169773926752311066093918926886126331897571218300092570251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1643551819965510231874436649299385187978896880680082751947213784909665283286380469302873733098395897 : Int) * 4928775593965838849945689667207438743244110169773926752311066093918926886126331897571218300092570251 = (1643551819965510231874436649299385187978896880680082751947213784909665283286380469302873733098395897 : Int) * 4928775593965838849945689667207438743244110169773926752311066093918926886126331897571218300092570251 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G033082F01LogY ^ 2) * q11EdgeS001G033082F01LogH2)) = q11EdgeS001G033082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082F01LogY ^ 2) 1 4 q11EdgeS001G033082F01LogH2 q11EdgeS001G033082F01LogH1 q11EdgeS001G033082F01LogH2_exact hBridge32
theorem q11EdgeS001G033082F01LogH0_exact : hsum (q11EdgeS001G033082F01LogY ^ 2) 0 6 = q11EdgeS001G033082F01LogH0 := by
  have hBridge1 : q11EdgeS001G033082F01LogY = N3.frac (-54067713935) (2144955541617) := rfl
  have hInt2 : (2144955541617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2144955541617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4600834275513477818974689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54067713935 : Int) * (-54067713935 : Int) * (4600834275513477818974689 : Int) = (2923317690156993184225 : Int) * 2144955541617 * 2144955541617 := rfl
  have hBridge6 : (q11EdgeS001G033082F01LogY * q11EdgeS001G033082F01LogY) = N3.frac (2923317690156993184225) (4600834275513477818974689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F01LogY ^ 2) = (q11EdgeS001G033082F01LogY * q11EdgeS001G033082F01LogY) := pow_two q11EdgeS001G033082F01LogY
  have hBridge8 : (q11EdgeS001G033082F01LogY ^ 2) = N3.frac (2923317690156993184225) (4600834275513477818974689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082F01LogH0 = N3.frac (22681284313142326399846336885414699361244057110956323908266004364106262429837463840745664369687643454140774137071229228501764) (22676479689032331502161967163518039356517962876262350395913172306027859456351644120776878711393389866891148389194119523376939) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082F01LogH1 = N3.frac (1643551819965510231874436649299385187978896880680082751947213784909665283286380469302873733098395897) (4928775593965838849945689667207438743244110169773926752311066093918926886126331897571218300092570251) := rfl
  have hInt19 : (4600834275513477818974689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4928775593965838849945689667207438743244110169773926752311066093918926886126331897571218300092570251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22676479689032331502161967163518039356517962876262350395913172306027859456351644120776878711393389866891148389194119523376939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2923317690156993184225 : Int) * (1643551819965510231874436649299385187978896880680082751947213784909665283286380469302873733098395897 : Int) * (22676479689032331502161967163518039356517962876262350395913172306027859456351644120776878711393389866891148389194119523376939 : Int) = (4804624109994897684369721896660004726094234693973512352832058078402973485819719968785658294253587249625747877109705124825 : Int) * 4600834275513477818974689 * 4928775593965838849945689667207438743244110169773926752311066093918926886126331897571218300092570251 := rfl
  have hBridge23 : ((q11EdgeS001G033082F01LogY ^ 2) * q11EdgeS001G033082F01LogH1) = N3.frac (4804624109994897684369721896660004726094234693973512352832058078402973485819719968785658294253587249625747877109705124825) (22676479689032331502161967163518039356517962876262350395913172306027859456351644120776878711393389866891148389194119523376939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22676479689032331502161967163518039356517962876262350395913172306027859456351644120776878711393389866891148389194119523376939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22676479689032331502161967163518039356517962876262350395913172306027859456351644120776878711393389866891148389194119523376939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 22676479689032331502161967163518039356517962876262350395913172306027859456351644120776878711393389866891148389194119523376939 + (4804624109994897684369721896660004726094234693973512352832058078402973485819719968785658294253587249625747877109705124825 : Int) * 1) * (22676479689032331502161967163518039356517962876262350395913172306027859456351644120776878711393389866891148389194119523376939 : Int) = (22681284313142326399846336885414699361244057110956323908266004364106262429837463840745664369687643454140774137071229228501764 : Int) * 1 * 22676479689032331502161967163518039356517962876262350395913172306027859456351644120776878711393389866891148389194119523376939 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G033082F01LogY ^ 2) * q11EdgeS001G033082F01LogH1)) = N3.frac (22681284313142326399846336885414699361244057110956323908266004364106262429837463840745664369687643454140774137071229228501764) (22676479689032331502161967163518039356517962876262350395913172306027859456351644120776878711393389866891148389194119523376939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22676479689032331502161967163518039356517962876262350395913172306027859456351644120776878711393389866891148389194119523376939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22676479689032331502161967163518039356517962876262350395913172306027859456351644120776878711393389866891148389194119523376939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22681284313142326399846336885414699361244057110956323908266004364106262429837463840745664369687643454140774137071229228501764 : Int) * 22676479689032331502161967163518039356517962876262350395913172306027859456351644120776878711393389866891148389194119523376939 = (22681284313142326399846336885414699361244057110956323908266004364106262429837463840745664369687643454140774137071229228501764 : Int) * 22676479689032331502161967163518039356517962876262350395913172306027859456351644120776878711393389866891148389194119523376939 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G033082F01LogY ^ 2) * q11EdgeS001G033082F01LogH1)) = q11EdgeS001G033082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082F01LogY ^ 2) 0 5 q11EdgeS001G033082F01LogH1 q11EdgeS001G033082F01LogH0 q11EdgeS001G033082F01LogH1_exact hBridge32
theorem q11EdgeS001G033082F01LogP0_exact : (q11EdgeS001G033082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G033082F01LogP0 := by
  have hBridge1 : q11EdgeS001G033082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G033082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G033082F01LogP1_exact : (q11EdgeS001G033082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G033082F01LogP1 := by
  have hBridge1 : q11EdgeS001G033082F01LogP1 = N3.frac (2923317690156993184225) (4600834275513477818974689) := rfl
  have hBridge2 : q11EdgeS001G033082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G033082F01LogY = N3.frac (-54067713935) (2144955541617) := rfl
  have hInt4 : (2144955541617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2144955541617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4600834275513477818974689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54067713935 : Int) * (-54067713935 : Int) * (4600834275513477818974689 : Int) = (2923317690156993184225 : Int) * 2144955541617 * 2144955541617 := rfl
  have hBridge8 : (q11EdgeS001G033082F01LogY * q11EdgeS001G033082F01LogY) = N3.frac (2923317690156993184225) (4600834275513477818974689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082F01LogY ^ 2) = (q11EdgeS001G033082F01LogY * q11EdgeS001G033082F01LogY) := pow_two q11EdgeS001G033082F01LogY
  have hBridge10 : (q11EdgeS001G033082F01LogY ^ 2) = N3.frac (2923317690156993184225) (4600834275513477818974689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4600834275513477818974689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4600834275513477818974689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2923317690156993184225 : Int) * (4600834275513477818974689 : Int) = (2923317690156993184225 : Int) * 1 * 4600834275513477818974689 := rfl
  have hBridge15 : (q11EdgeS001G033082F01LogP0 * (q11EdgeS001G033082F01LogY ^ 2)) = N3.frac (2923317690156993184225) (4600834275513477818974689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4600834275513477818974689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4600834275513477818974689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2923317690156993184225 : Int) * 4600834275513477818974689 = (2923317690156993184225 : Int) * 4600834275513477818974689 := rfl
  have hBridge19 : (q11EdgeS001G033082F01LogP0 * (q11EdgeS001G033082F01LogY ^ 2)) = q11EdgeS001G033082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082F01LogY ^ 2) 0 q11EdgeS001G033082F01LogP0 q11EdgeS001G033082F01LogP1 q11EdgeS001G033082F01LogP0_exact hBridge19
theorem q11EdgeS001G033082F01LogP2_exact : (q11EdgeS001G033082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G033082F01LogP2 := by
  have hBridge1 : q11EdgeS001G033082F01LogP2 = N3.frac (8545786317584818005333389740393104788850625) (21167676030739628323245648487909953486847222646721) := rfl
  have hBridge2 : q11EdgeS001G033082F01LogP1 = N3.frac (2923317690156993184225) (4600834275513477818974689) := rfl
  have hBridge3 : q11EdgeS001G033082F01LogY = N3.frac (-54067713935) (2144955541617) := rfl
  have hInt4 : (2144955541617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2144955541617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4600834275513477818974689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54067713935 : Int) * (-54067713935 : Int) * (4600834275513477818974689 : Int) = (2923317690156993184225 : Int) * 2144955541617 * 2144955541617 := rfl
  have hBridge8 : (q11EdgeS001G033082F01LogY * q11EdgeS001G033082F01LogY) = N3.frac (2923317690156993184225) (4600834275513477818974689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082F01LogY ^ 2) = (q11EdgeS001G033082F01LogY * q11EdgeS001G033082F01LogY) := pow_two q11EdgeS001G033082F01LogY
  have hBridge10 : (q11EdgeS001G033082F01LogY ^ 2) = N3.frac (2923317690156993184225) (4600834275513477818974689) := hBridge9.trans hBridge8
  have hInt11 : (4600834275513477818974689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4600834275513477818974689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21167676030739628323245648487909953486847222646721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2923317690156993184225 : Int) * (2923317690156993184225 : Int) * (21167676030739628323245648487909953486847222646721 : Int) = (8545786317584818005333389740393104788850625 : Int) * 4600834275513477818974689 * 4600834275513477818974689 := rfl
  have hBridge15 : (q11EdgeS001G033082F01LogP1 * (q11EdgeS001G033082F01LogY ^ 2)) = N3.frac (8545786317584818005333389740393104788850625) (21167676030739628323245648487909953486847222646721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21167676030739628323245648487909953486847222646721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21167676030739628323245648487909953486847222646721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8545786317584818005333389740393104788850625 : Int) * 21167676030739628323245648487909953486847222646721 = (8545786317584818005333389740393104788850625 : Int) * 21167676030739628323245648487909953486847222646721 := rfl
  have hBridge19 : (q11EdgeS001G033082F01LogP1 * (q11EdgeS001G033082F01LogY ^ 2)) = q11EdgeS001G033082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082F01LogY ^ 2) 1 q11EdgeS001G033082F01LogP1 q11EdgeS001G033082F01LogP2 q11EdgeS001G033082F01LogP1_exact hBridge19
theorem q11EdgeS001G033082F01LogP3_exact : (q11EdgeS001G033082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G033082F01LogP3 := by
  have hBridge1 : q11EdgeS001G033082F01LogP3 = N3.frac (24982048318497286756125690265930072671328006454092005896631390625) (97388969415191967711376345068054788970265443817530461400415116529087844769) := rfl
  have hBridge2 : q11EdgeS001G033082F01LogP2 = N3.frac (8545786317584818005333389740393104788850625) (21167676030739628323245648487909953486847222646721) := rfl
  have hBridge3 : q11EdgeS001G033082F01LogY = N3.frac (-54067713935) (2144955541617) := rfl
  have hInt4 : (2144955541617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2144955541617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4600834275513477818974689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54067713935 : Int) * (-54067713935 : Int) * (4600834275513477818974689 : Int) = (2923317690156993184225 : Int) * 2144955541617 * 2144955541617 := rfl
  have hBridge8 : (q11EdgeS001G033082F01LogY * q11EdgeS001G033082F01LogY) = N3.frac (2923317690156993184225) (4600834275513477818974689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082F01LogY ^ 2) = (q11EdgeS001G033082F01LogY * q11EdgeS001G033082F01LogY) := pow_two q11EdgeS001G033082F01LogY
  have hBridge10 : (q11EdgeS001G033082F01LogY ^ 2) = N3.frac (2923317690156993184225) (4600834275513477818974689) := hBridge9.trans hBridge8
  have hInt11 : (21167676030739628323245648487909953486847222646721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4600834275513477818974689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (97388969415191967711376345068054788970265443817530461400415116529087844769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8545786317584818005333389740393104788850625 : Int) * (2923317690156993184225 : Int) * (97388969415191967711376345068054788970265443817530461400415116529087844769 : Int) = (24982048318497286756125690265930072671328006454092005896631390625 : Int) * 21167676030739628323245648487909953486847222646721 * 4600834275513477818974689 := rfl
  have hBridge15 : (q11EdgeS001G033082F01LogP2 * (q11EdgeS001G033082F01LogY ^ 2)) = N3.frac (24982048318497286756125690265930072671328006454092005896631390625) (97388969415191967711376345068054788970265443817530461400415116529087844769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (97388969415191967711376345068054788970265443817530461400415116529087844769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (97388969415191967711376345068054788970265443817530461400415116529087844769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24982048318497286756125690265930072671328006454092005896631390625 : Int) * 97388969415191967711376345068054788970265443817530461400415116529087844769 = (24982048318497286756125690265930072671328006454092005896631390625 : Int) * 97388969415191967711376345068054788970265443817530461400415116529087844769 := rfl
  have hBridge19 : (q11EdgeS001G033082F01LogP2 * (q11EdgeS001G033082F01LogY ^ 2)) = q11EdgeS001G033082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082F01LogY ^ 2) 2 q11EdgeS001G033082F01LogP2 q11EdgeS001G033082F01LogP3 q11EdgeS001G033082F01LogP2_exact hBridge19
theorem q11EdgeS001G033082F01LogP4_exact : (q11EdgeS001G033082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G033082F01LogP4 := by
  have hBridge1 : q11EdgeS001G033082F01LogP4 = N3.frac (73030463785819883905168642232721278882253166199538769317856110910192294465308562890625) (448070508542348986358699060655221703931282742706720613846460553992629716920575627051928936372051841) := rfl
  have hBridge2 : q11EdgeS001G033082F01LogP3 = N3.frac (24982048318497286756125690265930072671328006454092005896631390625) (97388969415191967711376345068054788970265443817530461400415116529087844769) := rfl
  have hBridge3 : q11EdgeS001G033082F01LogY = N3.frac (-54067713935) (2144955541617) := rfl
  have hInt4 : (2144955541617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2144955541617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4600834275513477818974689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54067713935 : Int) * (-54067713935 : Int) * (4600834275513477818974689 : Int) = (2923317690156993184225 : Int) * 2144955541617 * 2144955541617 := rfl
  have hBridge8 : (q11EdgeS001G033082F01LogY * q11EdgeS001G033082F01LogY) = N3.frac (2923317690156993184225) (4600834275513477818974689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082F01LogY ^ 2) = (q11EdgeS001G033082F01LogY * q11EdgeS001G033082F01LogY) := pow_two q11EdgeS001G033082F01LogY
  have hBridge10 : (q11EdgeS001G033082F01LogY ^ 2) = N3.frac (2923317690156993184225) (4600834275513477818974689) := hBridge9.trans hBridge8
  have hInt11 : (97388969415191967711376345068054788970265443817530461400415116529087844769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4600834275513477818974689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (448070508542348986358699060655221703931282742706720613846460553992629716920575627051928936372051841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24982048318497286756125690265930072671328006454092005896631390625 : Int) * (2923317690156993184225 : Int) * (448070508542348986358699060655221703931282742706720613846460553992629716920575627051928936372051841 : Int) = (73030463785819883905168642232721278882253166199538769317856110910192294465308562890625 : Int) * 97388969415191967711376345068054788970265443817530461400415116529087844769 * 4600834275513477818974689 := rfl
  have hBridge15 : (q11EdgeS001G033082F01LogP3 * (q11EdgeS001G033082F01LogY ^ 2)) = N3.frac (73030463785819883905168642232721278882253166199538769317856110910192294465308562890625) (448070508542348986358699060655221703931282742706720613846460553992629716920575627051928936372051841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (448070508542348986358699060655221703931282742706720613846460553992629716920575627051928936372051841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (448070508542348986358699060655221703931282742706720613846460553992629716920575627051928936372051841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (73030463785819883905168642232721278882253166199538769317856110910192294465308562890625 : Int) * 448070508542348986358699060655221703931282742706720613846460553992629716920575627051928936372051841 = (73030463785819883905168642232721278882253166199538769317856110910192294465308562890625 : Int) * 448070508542348986358699060655221703931282742706720613846460553992629716920575627051928936372051841 := rfl
  have hBridge19 : (q11EdgeS001G033082F01LogP3 * (q11EdgeS001G033082F01LogY ^ 2)) = q11EdgeS001G033082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082F01LogY ^ 2) 3 q11EdgeS001G033082F01LogP3 q11EdgeS001G033082F01LogP4 q11EdgeS001G033082F01LogP3_exact hBridge19
theorem q11EdgeS001G033082F01LogP5_exact : (q11EdgeS001G033082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G033082F01LogP5 := by
  have hBridge1 : q11EdgeS001G033082F01LogP5 = N3.frac (213491246705456922828890186248787464475648834868260927591971735019915097714291464521809232741607889150390625) (2061498153548393772923815196683458123319814806932940945083015664184350859668331283706988973763035442444649853563101774852449) := rfl
  have hBridge2 : q11EdgeS001G033082F01LogP4 = N3.frac (73030463785819883905168642232721278882253166199538769317856110910192294465308562890625) (448070508542348986358699060655221703931282742706720613846460553992629716920575627051928936372051841) := rfl
  have hBridge3 : q11EdgeS001G033082F01LogY = N3.frac (-54067713935) (2144955541617) := rfl
  have hInt4 : (2144955541617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2144955541617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4600834275513477818974689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54067713935 : Int) * (-54067713935 : Int) * (4600834275513477818974689 : Int) = (2923317690156993184225 : Int) * 2144955541617 * 2144955541617 := rfl
  have hBridge8 : (q11EdgeS001G033082F01LogY * q11EdgeS001G033082F01LogY) = N3.frac (2923317690156993184225) (4600834275513477818974689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082F01LogY ^ 2) = (q11EdgeS001G033082F01LogY * q11EdgeS001G033082F01LogY) := pow_two q11EdgeS001G033082F01LogY
  have hBridge10 : (q11EdgeS001G033082F01LogY ^ 2) = N3.frac (2923317690156993184225) (4600834275513477818974689) := hBridge9.trans hBridge8
  have hInt11 : (448070508542348986358699060655221703931282742706720613846460553992629716920575627051928936372051841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4600834275513477818974689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2061498153548393772923815196683458123319814806932940945083015664184350859668331283706988973763035442444649853563101774852449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (73030463785819883905168642232721278882253166199538769317856110910192294465308562890625 : Int) * (2923317690156993184225 : Int) * (2061498153548393772923815196683458123319814806932940945083015664184350859668331283706988973763035442444649853563101774852449 : Int) = (213491246705456922828890186248787464475648834868260927591971735019915097714291464521809232741607889150390625 : Int) * 448070508542348986358699060655221703931282742706720613846460553992629716920575627051928936372051841 * 4600834275513477818974689 := rfl
  have hBridge15 : (q11EdgeS001G033082F01LogP4 * (q11EdgeS001G033082F01LogY ^ 2)) = N3.frac (213491246705456922828890186248787464475648834868260927591971735019915097714291464521809232741607889150390625) (2061498153548393772923815196683458123319814806932940945083015664184350859668331283706988973763035442444649853563101774852449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2061498153548393772923815196683458123319814806932940945083015664184350859668331283706988973763035442444649853563101774852449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2061498153548393772923815196683458123319814806932940945083015664184350859668331283706988973763035442444649853563101774852449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (213491246705456922828890186248787464475648834868260927591971735019915097714291464521809232741607889150390625 : Int) * 2061498153548393772923815196683458123319814806932940945083015664184350859668331283706988973763035442444649853563101774852449 = (213491246705456922828890186248787464475648834868260927591971735019915097714291464521809232741607889150390625 : Int) * 2061498153548393772923815196683458123319814806932940945083015664184350859668331283706988973763035442444649853563101774852449 := rfl
  have hBridge19 : (q11EdgeS001G033082F01LogP4 * (q11EdgeS001G033082F01LogY ^ 2)) = q11EdgeS001G033082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082F01LogY ^ 2) 4 q11EdgeS001G033082F01LogP4 q11EdgeS001G033082F01LogP5 q11EdgeS001G033082F01LogP4_exact hBridge19
theorem q11EdgeS001G033082F01LogP6_exact : (q11EdgeS001G033082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G033082F01LogP6 := by
  have hBridge1 : q11EdgeS001G033082F01LogP6 = N3.frac (624102738187733112663114247526952701113961265291572169724299566374526111673241219031930957183886989803005133636756904121337890625) (9484611363753196517368833686376758944862584174486418864677315951299997342714994386010963633854318991822118900538112165997014772672203890305440663361) := rfl
  have hBridge2 : q11EdgeS001G033082F01LogP5 = N3.frac (213491246705456922828890186248787464475648834868260927591971735019915097714291464521809232741607889150390625) (2061498153548393772923815196683458123319814806932940945083015664184350859668331283706988973763035442444649853563101774852449) := rfl
  have hBridge3 : q11EdgeS001G033082F01LogY = N3.frac (-54067713935) (2144955541617) := rfl
  have hInt4 : (2144955541617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2144955541617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4600834275513477818974689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54067713935 : Int) * (-54067713935 : Int) * (4600834275513477818974689 : Int) = (2923317690156993184225 : Int) * 2144955541617 * 2144955541617 := rfl
  have hBridge8 : (q11EdgeS001G033082F01LogY * q11EdgeS001G033082F01LogY) = N3.frac (2923317690156993184225) (4600834275513477818974689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082F01LogY ^ 2) = (q11EdgeS001G033082F01LogY * q11EdgeS001G033082F01LogY) := pow_two q11EdgeS001G033082F01LogY
  have hBridge10 : (q11EdgeS001G033082F01LogY ^ 2) = N3.frac (2923317690156993184225) (4600834275513477818974689) := hBridge9.trans hBridge8
  have hInt11 : (2061498153548393772923815196683458123319814806932940945083015664184350859668331283706988973763035442444649853563101774852449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4600834275513477818974689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9484611363753196517368833686376758944862584174486418864677315951299997342714994386010963633854318991822118900538112165997014772672203890305440663361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (213491246705456922828890186248787464475648834868260927591971735019915097714291464521809232741607889150390625 : Int) * (2923317690156993184225 : Int) * (9484611363753196517368833686376758944862584174486418864677315951299997342714994386010963633854318991822118900538112165997014772672203890305440663361 : Int) = (624102738187733112663114247526952701113961265291572169724299566374526111673241219031930957183886989803005133636756904121337890625 : Int) * 2061498153548393772923815196683458123319814806932940945083015664184350859668331283706988973763035442444649853563101774852449 * 4600834275513477818974689 := rfl
  have hBridge15 : (q11EdgeS001G033082F01LogP5 * (q11EdgeS001G033082F01LogY ^ 2)) = N3.frac (624102738187733112663114247526952701113961265291572169724299566374526111673241219031930957183886989803005133636756904121337890625) (9484611363753196517368833686376758944862584174486418864677315951299997342714994386010963633854318991822118900538112165997014772672203890305440663361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9484611363753196517368833686376758944862584174486418864677315951299997342714994386010963633854318991822118900538112165997014772672203890305440663361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9484611363753196517368833686376758944862584174486418864677315951299997342714994386010963633854318991822118900538112165997014772672203890305440663361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (624102738187733112663114247526952701113961265291572169724299566374526111673241219031930957183886989803005133636756904121337890625 : Int) * 9484611363753196517368833686376758944862584174486418864677315951299997342714994386010963633854318991822118900538112165997014772672203890305440663361 = (624102738187733112663114247526952701113961265291572169724299566374526111673241219031930957183886989803005133636756904121337890625 : Int) * 9484611363753196517368833686376758944862584174486418864677315951299997342714994386010963633854318991822118900538112165997014772672203890305440663361 := rfl
  have hBridge19 : (q11EdgeS001G033082F01LogP5 * (q11EdgeS001G033082F01LogY ^ 2)) = q11EdgeS001G033082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082F01LogY ^ 2) 5 q11EdgeS001G033082F01LogP5 q11EdgeS001G033082F01LogP6 q11EdgeS001G033082F01LogP5_exact hBridge19
def q11EdgeS001G033082F01LogPositive : QI := ⟨((2993051200423 : Rat) / 1099511627776), ((2993051200425 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G033082F01LogPositive_exact : logPos q11EdgeS001G033082F01LogArgument q11EdgeS001G033082F01LogK = q11EdgeS001G033082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G033082F01LogArgument q11EdgeS001G033082F01LogK q11EdgeS001G033082F01LogDown q11EdgeS001G033082F01LogUp q11EdgeS001G033082F01LogY q11EdgeS001G033082F01LogH0 q11EdgeS001G033082F01LogP6 q11EdgeS001G033082F01LogPositive
    q11EdgeS001G033082F01LogDown_exact q11EdgeS001G033082F01LogUp_exact q11EdgeS001G033082F01LogY_exact q11EdgeS001G033082F01LogH0_exact q11EdgeS001G033082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082F01LogDown = N3.frac (1045443913841) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G033082F01LogUp = N3.frac (522721956921) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G033082F01LogY = N3.frac (-54067713935) (2144955541617) := rfl
  have hBridge7 : q11EdgeS001G033082F01LogH0 = N3.frac (22681284313142326399846336885414699361244057110956323908266004364106262429837463840745664369687643454140774137071229228501764) (22676479689032331502161967163518039356517962876262350395913172306027859456351644120776878711393389866891148389194119523376939) := rfl
  have hBridge8 : q11EdgeS001G033082F01LogP6 = N3.frac (624102738187733112663114247526952701113961265291572169724299566374526111673241219031930957183886989803005133636756904121337890625) (9484611363753196517368833686376758944862584174486418864677315951299997342714994386010963633854318991822118900538112165997014772672203890305440663361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1045443913841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1045443913840 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G033082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2144955541617 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2144955541616 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-54067713935 : Int) * 1 < (0 : Int) * 2144955541617 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54067713934 rfl
  have hBridge16 : q11EdgeS001G033082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G033082F01LogY) = N3.frac (54067713935) (2144955541617) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-54067713935) (2144955541617))
  have hInt18 : (2144955541617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (22676479689032331502161967163518039356517962876262350395913172306027859456351644120776878711393389866891148389194119523376939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (48640040773355244351844113483682005311109909220442808946051372886980632154089895985889403639207525590691142729126989752416416085592570363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-54067713935 : Int) * (22681284313142326399846336885414699361244057110956323908266004364106262429837463840745664369687643454140774137071229228501764 : Int) * (48640040773355244351844113483682005311109909220442808946051372886980632154089895985889403639207525590691142729126989752416416085592570363 : Int) = (-1226325191921382264727290170678240838907770905593989075351327505843958978998490003487342978231793591582758667262613700645444124594881340 : Int) * 2144955541617 * 22676479689032331502161967163518039356517962876262350395913172306027859456351644120776878711393389866891148389194119523376939 := rfl
  have hBridge22 : (q11EdgeS001G033082F01LogY * q11EdgeS001G033082F01LogH0) = N3.frac (-1226325191921382264727290170678240838907770905593989075351327505843958978998490003487342978231793591582758667262613700645444124594881340) (48640040773355244351844113483682005311109909220442808946051372886980632154089895985889403639207525590691142729126989752416416085592570363) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (48640040773355244351844113483682005311109909220442808946051372886980632154089895985889403639207525590691142729126989752416416085592570363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48640040773355244351844113483682005311109909220442808946051372886980632154089895985889403639207525590691142729126989752416416085592570363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1226325191921382264727290170678240838907770905593989075351327505843958978998490003487342978231793591582758667262613700645444124594881340 : Int) * (48640040773355244351844113483682005311109909220442808946051372886980632154089895985889403639207525590691142729126989752416416085592570363 : Int) = (-2452650383842764529454580341356481677815541811187978150702655011687917957996980006974685956463587183165517334525227401290888249189762680 : Int) * 1 * 48640040773355244351844113483682005311109909220442808946051372886980632154089895985889403639207525590691142729126989752416416085592570363 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G033082F01LogY * q11EdgeS001G033082F01LogH0)) = N3.frac (-2452650383842764529454580341356481677815541811187978150702655011687917957996980006974685956463587183165517334525227401290888249189762680) (48640040773355244351844113483682005311109909220442808946051372886980632154089895985889403639207525590691142729126989752416416085592570363) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2144955541617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9484611363753196517368833686376758944862584174486418864677315951299997342714994386010963633854318991822118900538112165997014772672203890305440663361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20344069704765990637827904807517855696898773677623769408694658466254519395493901552513260869354081270378502440024298933766823832522257225931160933641349522594737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54067713935 : Int) * (624102738187733112663114247526952701113961265291572169724299566374526111673241219031930957183886989803005133636756904121337890625 : Int) * (20344069704765990637827904807517855696898773677623769408694658466254519395493901552513260869354081270378502440024298933766823832522257225931160933641349522594737 : Int) = (33743808314384554261596387161510059846105213526455368439060696772982422877136670424869120623689134956037143568808618493168719599788818359375 : Int) * 2144955541617 * 9484611363753196517368833686376758944862584174486418864677315951299997342714994386010963633854318991822118900538112165997014772672203890305440663361 := rfl
  have hBridge32 : ((-q11EdgeS001G033082F01LogY) * q11EdgeS001G033082F01LogP6) = N3.frac (33743808314384554261596387161510059846105213526455368439060696772982422877136670424869120623689134956037143568808618493168719599788818359375) (20344069704765990637827904807517855696898773677623769408694658466254519395493901552513260869354081270378502440024298933766823832522257225931160933641349522594737) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2144955541617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2144955541617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4600834275513477818974689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-54067713935 : Int) * (-54067713935 : Int) * (4600834275513477818974689 : Int) = (2923317690156993184225 : Int) * 2144955541617 * 2144955541617 := rfl
  have hBridge37 : (q11EdgeS001G033082F01LogY * q11EdgeS001G033082F01LogY) = N3.frac (2923317690156993184225) (4600834275513477818974689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G033082F01LogY ^ 2) = (q11EdgeS001G033082F01LogY * q11EdgeS001G033082F01LogY) := pow_two q11EdgeS001G033082F01LogY
  have hBridge39 : (q11EdgeS001G033082F01LogY ^ 2) = N3.frac (2923317690156993184225) (4600834275513477818974689) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4600834275513477818974689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4600834275513477818974689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4600834275513477818974689 - (2923317690156993184225 : Int) * 1) * (4600834275513477818974689 : Int) = (4597910957823320825790464 : Int) * 1 * 4600834275513477818974689 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G033082F01LogY ^ 2)) = N3.frac (4597910957823320825790464) (4600834275513477818974689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (20344069704765990637827904807517855696898773677623769408694658466254519395493901552513260869354081270378502440024298933766823832522257225931160933641349522594737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4600834275513477818974689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20331143314616653654068826502752663507254476673373811310563499353704497506954502123488389553202284037625193293718440971592711356870890488419872996437959546765312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4597910957823320825790464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (33743808314384554261596387161510059846105213526455368439060696772982422877136670424869120623689134956037143568808618493168719599788818359375 : Int) * 4600834275513477818974689 * (20331143314616653654068826502752663507254476673373811310563499353704497506954502123488389553202284037625193293718440971592711356870890488419872996437959546765312 : Int) = (33743808314384554261596387161510059846105213526455368439060696772982422877136670424869120623689134956037143568808618493168719599788818359375 : Int) * 20344069704765990637827904807517855696898773677623769408694658466254519395493901552513260869354081270378502440024298933766823832522257225931160933641349522594737 * (4597910957823320825790464 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G033082F01LogY) * q11EdgeS001G033082F01LogP6) / ((1 : Rat) - (q11EdgeS001G033082F01LogY ^ 2))) = N3.frac (33743808314384554261596387161510059846105213526455368439060696772982422877136670424869120623689134956037143568808618493168719599788818359375) (20331143314616653654068826502752663507254476673373811310563499353704497506954502123488389553202284037625193293718440971592711356870890488419872996437959546765312) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20331143314616653654068826502752663507254476673373811310563499353704497506954502123488389553202284037625193293718440971592711356870890488419872996437959546765312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (10165571657308326827034413251376331753627238336686905655281749676852248753477251061744194776601142018812596646859220485796355678435445244209936498218979773382656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (33743808314384554261596387161510059846105213526455368439060696772982422877136670424869120623689134956037143568808618493168719599788818359375 : Int) * (10165571657308326827034413251376331753627238336686905655281749676852248753477251061744194776601142018812596646859220485796355678435445244209936498218979773382656 : Int) = (33743808314384554261596387161510059846105213526455368439060696772982422877136670424869120623689134956037143568808618493168719599788818359375 : Int) * 1 * 20331143314616653654068826502752663507254476673373811310563499353704497506954502123488389553202284037625193293718440971592711356870890488419872996437959546765312 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G033082F01LogY) * q11EdgeS001G033082F01LogP6) / ((1 : Rat) - (q11EdgeS001G033082F01LogY ^ 2)))) = N3.frac (33743808314384554261596387161510059846105213526455368439060696772982422877136670424869120623689134956037143568808618493168719599788818359375) (10165571657308326827034413251376331753627238336686905655281749676852248753477251061744194776601142018812596646859220485796355678435445244209936498218979773382656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS001G033082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS001G033082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G033082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G033082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((522721956921 : Int) * 1099511627776 - (1045443913841 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G033082F01LogUp - q11EdgeS001G033082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1045443913841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1045443913841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1045443913841 : Int) = (1 : Int) * 1099511627776 * (1045443913841 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G033082F01LogUp - q11EdgeS001G033082F01LogDown) / q11EdgeS001G033082F01LogDown) = N3.frac (1) (1045443913841) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (48640040773355244351844113483682005311109909220442808946051372886980632154089895985889403639207525590691142729126989752416416085592570363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10165571657308326827034413251376331753627238336686905655281749676852248753477251061744194776601142018812596646859220485796355678435445244209936498218979773382656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (111821288230391595097378545765139649289899621703555962208099246445374736288249761679186142542612562206938563115451425343759912462789897686309301480408777507209216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2452650383842764529454580341356481677815541811187978150702655011687917957996980006974685956463587183165517334525227401290888249189762680 : Int) * 10165571657308326827034413251376331753627238336686905655281749676852248753477251061744194776601142018812596646859220485796355678435445244209936498218979773382656 - (33743808314384554261596387161510059846105213526455368439060696772982422877136670424869120623689134956037143568808618493168719599788818359375 : Int) * 48640040773355244351844113483682005311109909220442808946051372886980632154089895985889403639207525590691142729126989752416416085592570363) * (111821288230391595097378545765139649289899621703555962208099246445374736288249761679186142542612562206938563115451425343759912462789897686309301480408777507209216 : Int) = (-5638534037790110467646625681980698225419064772566268628594357134085118682040510111426862795877994115186685796350715626455843442693757668145559135727350785494885 : Int) * 48640040773355244351844113483682005311109909220442808946051372886980632154089895985889403639207525590691142729126989752416416085592570363 * 10165571657308326827034413251376331753627238336686905655281749676852248753477251061744194776601142018812596646859220485796355678435445244209936498218979773382656 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G033082F01LogY * q11EdgeS001G033082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G033082F01LogY) * q11EdgeS001G033082F01LogP6) / ((1 : Rat) - (q11EdgeS001G033082F01LogY ^ 2))))) = N3.frac (-5638534037790110467646625681980698225419064772566268628594357134085118682040510111426862795877994115186685796350715626455843442693757668145559135727350785494885) (111821288230391595097378545765139649289899621703555962208099246445374736288249761679186142542612562206938563115451425343759912462789897686309301480408777507209216) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G033082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (111821288230391595097378545765139649289899621703555962208099246445374736288249761679186142542612562206938563115451425343759912462789897686309301480408777507209216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (53320545306392476605119011766977142949056444980409604171800254080474250930905228461831160804086953261822969014859879180793720466036747782854700794414891008000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5638534037790110467646625681980698225419064772566268628594357134085118682040510111426862795877994115186685796350715626455843442693757668145559135727350785494885 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 111821288230391595097378545765139649289899621703555962208099246445374736288249761679186142542612562206938563115451425343759912462789897686309301480408777507209216) * (53320545306392476605119011766977142949056444980409604171800254080474250930905228461831160804086953261822969014859879180793720466036747782854700794414891008000000000000000000000 : Int) = (145147280033167653385376491678219081323941755309281829885961281696328227854220878630031613548944135422285515327748995028275651774790864698133756454478389553467570448547085573719 : Int) * 111821288230391595097378545765139649289899621703555962208099246445374736288249761679186142542612562206938563115451425343759912462789897686309301480408777507209216 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G033082F01LogY * q11EdgeS001G033082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G033082F01LogY) * q11EdgeS001G033082F01LogP6) / ((1 : Rat) - (q11EdgeS001G033082F01LogY ^ 2))))) + ((q11EdgeS001G033082F01LogK : Rat) * L2.lo)) = N3.frac (145147280033167653385376491678219081323941755309281829885961281696328227854220878630031613548944135422285515327748995028275651774790864698133756454478389553467570448547085573719) (53320545306392476605119011766977142949056444980409604171800254080474250930905228461831160804086953261822969014859879180793720466036747782854700794414891008000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (48640040773355244351844113483682005311109909220442808946051372886980632154089895985889403639207525590691142729126989752416416085592570363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10165571657308326827034413251376331753627238336686905655281749676852248753477251061744194776601142018812596646859220485796355678435445244209936498218979773382656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (37273762743463865032459515255046549763299873901185320736033082148458245429416587226395380847537520735646187705150475114586637487596632562103100493469592502403072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2452650383842764529454580341356481677815541811187978150702655011687917957996980006974685956463587183165517334525227401290888249189762680 : Int) * 10165571657308326827034413251376331753627238336686905655281749676852248753477251061744194776601142018812596646859220485796355678435445244209936498218979773382656 + (33743808314384554261596387161510059846105213526455368439060696772982422877136670424869120623689134956037143568808618493168719599788818359375 : Int) * 48640040773355244351844113483682005311109909220442808946051372886980632154089895985889403639207525590691142729126989752416416085592570363) * (37273762743463865032459515255046549763299873901185320736033082148458245429416587226395380847537520735646187705150475114586637487596632562103100493469592502403072 : Int) = (-1879511345930036822301420633021412677221314751671015770660014145501033525460391594140416497526995788613188380876518219141008761393322687098615768177332260529545 : Int) * 48640040773355244351844113483682005311109909220442808946051372886980632154089895985889403639207525590691142729126989752416416085592570363 * 10165571657308326827034413251376331753627238336686905655281749676852248753477251061744194776601142018812596646859220485796355678435445244209936498218979773382656 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G033082F01LogY * q11EdgeS001G033082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G033082F01LogY) * q11EdgeS001G033082F01LogP6) / ((1 : Rat) - (q11EdgeS001G033082F01LogY ^ 2))))) = N3.frac (-1879511345930036822301420633021412677221314751671015770660014145501033525460391594140416497526995788613188380876518219141008761393322687098615768177332260529545) (37273762743463865032459515255046549763299873901185320736033082148458245429416587226395380847537520735646187705150475114586637487596632562103100493469592502403072) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (37273762743463865032459515255046549763299873901185320736033082148458245429416587226395380847537520735646187705150475114586637487596632562103100493469592502403072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1045443913841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (37273762743463865032459515255046549763299873901185320736033082148458245429416587226395380847537520735646187705150475114586637487596632562103100493469592502403072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1879511345930036822301420633021412677221314751671015770660014145501033525460391594140416497526995788613188380876518219141008761393322687098615768177332260529545 : Int) * 1045443913841 + (1 : Int) * 37273762743463865032459515255046549763299873901185320736033082148458245429416587226395380847537520735646187705150475114586637487596632562103100493469592502403072) * (37273762743463865032459515255046549763299873901185320736033082148458245429416587226395380847537520735646187705150475114586637487596632562103100493469592502403072 : Int) = (-1879511345894383295364218743283811109698750170555296881603872369447842378813269175915397252999475930931551737758591556304363452359926523845513103389762963727753 : Int) * 37273762743463865032459515255046549763299873901185320736033082148458245429416587226395380847537520735646187705150475114586637487596632562103100493469592502403072 * 1045443913841 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G033082F01LogY * q11EdgeS001G033082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G033082F01LogY) * q11EdgeS001G033082F01LogP6) / ((1 : Rat) - (q11EdgeS001G033082F01LogY ^ 2))))) + ((q11EdgeS001G033082F01LogUp - q11EdgeS001G033082F01LogDown) / q11EdgeS001G033082F01LogDown)) = N3.frac (-1879511345894383295364218743283811109698750170555296881603872369447842378813269175915397252999475930931551737758591556304363452359926523845513103389762963727753) (37273762743463865032459515255046549763299873901185320736033082148458245429416587226395380847537520735646187705150475114586637487596632562103100493469592502403072) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G033082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (37273762743463865032459515255046549763299873901185320736033082148458245429416587226395380847537520735646187705150475114586637487596632562103100493469592502403072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (17773515102130825535039670588992380983018814993469868057266751360158083643635076153943720268028984420607656338286626393597906822012249260951566931471630336000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1879511345894383295364218743283811109698750170555296881603872369447842378813269175915397252999475930931551737758591556304363452359926523845513103389762963727753 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 37273762743463865032459515255046549763299873901185320736033082148458245429416587226395380847537520735646187705150475114586637487596632562103100493469592502403072) * (17773515102130825535039670588992380983018814993469868057266751360158083643635076153943720268028984420607656338286626393597906822012249260951566931471630336000000000000000000000 : Int) = (48382426677739552055112574081581645665705907897048305621138542865844400897879302283953067207245486077980309835094587266907508692563691978677855029333668564779040894068567389667 : Int) * 37273762743463865032459515255046549763299873901185320736033082148458245429416587226395380847537520735646187705150475114586637487596632562103100493469592502403072 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G033082F01LogY * q11EdgeS001G033082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G033082F01LogY) * q11EdgeS001G033082F01LogP6) / ((1 : Rat) - (q11EdgeS001G033082F01LogY ^ 2))))) + ((q11EdgeS001G033082F01LogUp - q11EdgeS001G033082F01LogDown) / q11EdgeS001G033082F01LogDown)) + ((q11EdgeS001G033082F01LogK : Rat) * L2.hi)) = N3.frac (48382426677739552055112574081581645665705907897048305621138542865844400897879302283953067207245486077980309835094587266907508692563691978677855029333668564779040894068567389667) (17773515102130825535039670588992380983018814993469868057266751360158083643635076153943720268028984420607656338286626393597906822012249260951566931471630336000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (53320545306392476605119011766977142949056444980409604171800254080474250930905228461831160804086953261822969014859879180793720466036747782854700794414891008000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2993051200423 : Int) * 53320545306392476605119011766977142949056444980409604171800254080474250930905228461831160804086953261822969014859879180793720466036747782854700794414891008000000000000000000000 ≤ (145147280033167653385376491678219081323941755309281829885961281696328227854220878630031613548944135422285515327748995028275651774790864698133756454478389553467570448547085573719 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20109404738061483792380057554257556923336614808194087901263536484202617020170610119341199474195277000000558272102142516056053515475478125099277547053672725960513340544536018944 rfl
  have hInt115 : (145147280033167653385376491678219081323941755309281829885961281696328227854220878630031613548944135422285515327748995028275651774790864698133756454478389553467570448547085573719 : Int) * 1099511627776 < ((2993051200423 : Int)+1) * 53320545306392476605119011766977142949056444980409604171800254080474250930905228461831160804086953261822969014859879180793720466036747782854700794414891008000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33211140568330992812738954212719586025719830172215516270536717596271633910734618342489961329891676261822410742757736664737666950561269657755423247361218282039486659455463981055 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G033082F01LogY * q11EdgeS001G033082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G033082F01LogY) * q11EdgeS001G033082F01LogP6) / ((1 : Rat) - (q11EdgeS001G033082F01LogY ^ 2))))) + ((q11EdgeS001G033082F01LogK : Rat) * L2.lo))) = N3.frac (2993051200423) 1099511627776 := root129_rdn_cert (2993051200423 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (17773515102130825535039670588992380983018814993469868057266751360158083643635076153943720268028984420607656338286626393597906822012249260951566931471630336000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2993051200425 : Int)-1) * 17773515102130825535039670588992380983018814993469868057266751360158083643635076153943720268028984420607656338286626393597906822012249260951566931471630336000000000000000000000 < (48382426677739552055112574081581645665705907897048305621138542865844400897879302283953067207245486077980309835094587266907508692563691978677855029333668564779040894068567389667 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7622336349314260520050424730744556400557229325627085933442207973423091054482519065799890303136610427632418020940938200112956308968434861864830236710492741400913969114452590591 rfl
  have hInt119 : (48382426677739552055112574081581645665705907897048305621138542865844400897879302283953067207245486077980309835094587266907508692563691978677855029333668564779040894068567389667 : Int) * 1099511627776 ≤ (2993051200425 : Int) * 17773515102130825535039670588992380983018814993469868057266751360158083643635076153943720268028984420607656338286626393597906822012249260951566931471630336000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10151178752816565014989245858247824582461585667842782123824543386734992589152557088143829964892373992975238317345688193484950513043814399086736694761137594599086030885547409408 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G033082F01LogY * q11EdgeS001G033082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G033082F01LogY) * q11EdgeS001G033082F01LogP6) / ((1 : Rat) - (q11EdgeS001G033082F01LogY ^ 2))))) + ((q11EdgeS001G033082F01LogUp - q11EdgeS001G033082F01LogDown) / q11EdgeS001G033082F01LogDown)) + ((q11EdgeS001G033082F01LogK : Rat) * L2.hi))) = N3.frac (2993051200425) 1099511627776 := root129_rup_cert (2993051200425 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G033082F01LogPositive.lo = N3.frac (2993051200423) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G033082F01LogPositive.hi = N3.frac (2993051200425) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2993051200423 : Int) * 1099511627776 = (2993051200423 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G033082F01LogY * q11EdgeS001G033082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G033082F01LogY) * q11EdgeS001G033082F01LogP6) / ((1 : Rat) - (q11EdgeS001G033082F01LogY ^ 2))))) + ((q11EdgeS001G033082F01LogK : Rat) * L2.lo))) = q11EdgeS001G033082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2993051200425 : Int) * 1099511627776 = (2993051200425 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G033082F01LogY * q11EdgeS001G033082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G033082F01LogY) * q11EdgeS001G033082F01LogP6) / ((1 : Rat) - (q11EdgeS001G033082F01LogY ^ 2))))) + ((q11EdgeS001G033082F01LogUp - q11EdgeS001G033082F01LogDown) / q11EdgeS001G033082F01LogDown)) + ((q11EdgeS001G033082F01LogK : Rat) * L2.hi))) = q11EdgeS001G033082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G033082F01LogValue : QI := ⟨((2993051200423 : Rat) / 1099511627776), ((2993051200425 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G033082F01LogValue_exact : logI q11EdgeS001G033082F01LogArgument = q11EdgeS001G033082F01LogValue := by
  refine q11LogI082_exact q11EdgeS001G033082F01LogArgument q11EdgeS001G033082F01LogK q11EdgeS001G033082F01LogPositive q11EdgeS001G033082F01LogValue q11EdgeS001G033082F01LogK_exact q11EdgeS001G033082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082F01LogArgument = N3.frac (382756651501211837216272230516970147277797241) (25159491064179920738934272409712206025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25159491064179920738934272409712206025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25159491064179920738934272409712206024999999 rfl
  have hInt7 : (0 : Int) * 25159491064179920738934272409712206025000000 < (382756651501211837216272230516970147277797241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 382756651501211837216272230516970147277797240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G033082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G033082F01LogPositive.lo = N3.frac (2993051200423) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G033082F01LogPositive.hi = N3.frac (2993051200425) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G033082F01LogValue.lo = N3.frac (2993051200423) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G033082F01LogValue.hi = N3.frac (2993051200425) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2993051200423 : Int) * 1099511627776 = (2993051200423 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G033082F01LogPositive.lo = q11EdgeS001G033082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2993051200425 : Int) * 1099511627776 = (2993051200425 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G033082F01LogPositive.hi = q11EdgeS001G033082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G033082F01AtanMagnitude : Rat := ((19553493877530123795829 : Rat) / 646164594050000000000)
def q11EdgeS001G033082F01AtanReduced : Rat := ((646164594050000000000 : Rat) / 19553493877530123795829)
def q11EdgeS001G033082F01AtanRatio : Rat := ((646164594050000000000 : Rat) / 19553493877530123795829)
def q11EdgeS001G033082F01AtanDown : Rat := ((18167225997 : Rat) / 549755813888)
def q11EdgeS001G033082F01AtanUp : Rat := ((36334451995 : Rat) / 1099511627776)
def q11EdgeS001G033082F01AtanIndex : Nat := 0
theorem q11EdgeS001G033082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G033082F01AtanArgument = q11EdgeS001G033082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G033082F01AtanArgument = N3.frac (19553493877530123795829) (646164594050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (646164594050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 646164594049999999999 rfl
  have hInt5 : (0 : Int) * 646164594050000000000 ≤ (19553493877530123795829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19553493877530123795829 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G033082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G033082F01AtanMagnitude = N3.frac (19553493877530123795829) (646164594050000000000) := rfl
  have hInt8 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19553493877530123795829 : Int) * 646164594050000000000 = (19553493877530123795829 : Int) * 646164594050000000000 := rfl
  have hBridge11 : q11EdgeS001G033082F01AtanArgument = q11EdgeS001G033082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G033082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G033082F01AtanMagnitude = q11EdgeS001G033082F01AtanReduced := by
  have hBridge1 : q11EdgeS001G033082F01AtanMagnitude = N3.frac (19553493877530123795829) (646164594050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (646164594050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 646164594049999999999 rfl
  have hInt5 : (1 : Int) * 646164594050000000000 < (19553493877530123795829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18907329283480123795828 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G033082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19553493877530123795829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19553493877530123795829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 646164594050000000000 * (19553493877530123795829 : Int) = (646164594050000000000 : Int) * 1 * (19553493877530123795829 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G033082F01AtanMagnitude) = N3.frac (646164594050000000000) (19553493877530123795829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G033082F01AtanReduced = N3.frac (646164594050000000000) (19553493877530123795829) := rfl
  have hInt14 : (19553493877530123795829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19553493877530123795829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (646164594050000000000 : Int) * 19553493877530123795829 = (646164594050000000000 : Int) * 19553493877530123795829 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G033082F01AtanMagnitude) = q11EdgeS001G033082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G033082F01AtanIndex_exact : atIdx q11EdgeS001G033082F01AtanReduced = q11EdgeS001G033082F01AtanIndex := by
  have hBridge1 : q11EdgeS001G033082F01AtanReduced = N3.frac (646164594050000000000) (19553493877530123795829) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19553493877530123795829 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19553493877530123795828 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (646164594050000000000 : Int) * 8 < (1 : Int) * 19553493877530123795829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14384177125130123795828 rfl
  have hBridge13 : q11EdgeS001G033082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G033082F01AtanIndex]
theorem q11EdgeS001G033082F01AtanRatio_exact : (q11EdgeS001G033082F01AtanReduced - (q11EdgeS001G033082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G033082F01AtanReduced * ((q11EdgeS001G033082F01AtanIndex : Rat) / 4)) = q11EdgeS001G033082F01AtanRatio := by
  have hBridge1 : q11EdgeS001G033082F01AtanReduced = N3.frac (646164594050000000000) (19553493877530123795829) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G033082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G033082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G033082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G033082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19553493877530123795829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19553493877530123795829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((646164594050000000000 : Int) * 1 - (0 : Int) * 19553493877530123795829) * (19553493877530123795829 : Int) = (646164594050000000000 : Int) * 19553493877530123795829 * 1 := rfl
  have hBridge16 : (q11EdgeS001G033082F01AtanReduced - ((q11EdgeS001G033082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (646164594050000000000) (19553493877530123795829) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19553493877530123795829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (646164594050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19553493877530123795829 * 1 := rfl
  have hBridge22 : (q11EdgeS001G033082F01AtanReduced * ((q11EdgeS001G033082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G033082F01AtanReduced * ((q11EdgeS001G033082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19553493877530123795829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19553493877530123795829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (646164594050000000000 : Int) * 1 * (19553493877530123795829 : Int) = (646164594050000000000 : Int) * 19553493877530123795829 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G033082F01AtanReduced - ((q11EdgeS001G033082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G033082F01AtanReduced * ((q11EdgeS001G033082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (646164594050000000000) (19553493877530123795829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G033082F01AtanRatio = N3.frac (646164594050000000000) (19553493877530123795829) := rfl
  have hInt35 : (19553493877530123795829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19553493877530123795829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (646164594050000000000 : Int) * 19553493877530123795829 = (646164594050000000000 : Int) * 19553493877530123795829 := rfl
  have hBridge38 : ((q11EdgeS001G033082F01AtanReduced - ((q11EdgeS001G033082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G033082F01AtanReduced * ((q11EdgeS001G033082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G033082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G033082F01AtanDown_exact : rdn q11EdgeS001G033082F01AtanRatio = q11EdgeS001G033082F01AtanDown := by
  have hBridge1 : q11EdgeS001G033082F01AtanRatio = N3.frac (646164594050000000000) (19553493877530123795829) := rfl
  have hInt2 : 0 < (19553493877530123795829 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (36334451994 : Int) * 19553493877530123795829 ≤ (646164594050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7042545984374142066974 rfl
  have hInt4 : (646164594050000000000 : Int) * 1099511627776 < ((36334451994 : Int)+1) * 19553493877530123795829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12510947893155981728854 rfl
  have hBridge5 : (rdn q11EdgeS001G033082F01AtanRatio) = N3.frac (36334451994) 1099511627776 := root129_rdn_cert (36334451994 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G033082F01AtanDown = N3.frac (18167225997) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (36334451994 : Int) * 549755813888 = (18167225997 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G033082F01AtanRatio) = q11EdgeS001G033082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G033082F01AtanUp_exact : rup q11EdgeS001G033082F01AtanRatio = q11EdgeS001G033082F01AtanUp := by
  have hBridge1 : q11EdgeS001G033082F01AtanRatio = N3.frac (646164594050000000000) (19553493877530123795829) := rfl
  have hInt2 : 0 < (19553493877530123795829 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((36334451995 : Int)-1) * 19553493877530123795829 < (646164594050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7042545984374142066973 rfl
  have hInt4 : (646164594050000000000 : Int) * 1099511627776 ≤ (36334451995 : Int) * 19553493877530123795829 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12510947893155981728855 rfl
  have hBridge5 : (rup q11EdgeS001G033082F01AtanRatio) = N3.frac (36334451995) 1099511627776 := root129_rup_cert (36334451995 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G033082F01AtanUp = N3.frac (36334451995) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (36334451995 : Int) * 1099511627776 = (36334451995 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G033082F01AtanRatio) = q11EdgeS001G033082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G033082F01AtanH0 : Rat := ((970512256886455520201411198838828924025295684926887797262604244346554692142696957301088515823841744131339634881420009093 : Rat) / (385 * 2 ^ 390))
def q11EdgeS001G033082F01AtanH1 : Rat := ((3210221106394962954726442969280107585465112175695992869525821146900707329707722373545427786695049 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS001G033082F01AtanH2 : Rat := ((2124081149336703005089712313699478810696700543633406061471764404934714293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS001G033082F01AtanH3 : Rat := ((1003929713670162926360896326931165091044323465975 : Rat) / (77 * 2 ^ 156))
def q11EdgeS001G033082F01AtanH4 : Rat := ((3321575571036395576645903 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G033082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G033082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G033082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G033082F01AtanP1 : Rat := ((330048100426072644009 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G033082F01AtanP2 : Rat := ((108931748594858933415831563772820043592081 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G033082F01AtanP3 : Rat := ((35952716699823698882256933848105123265566044479528589524492729 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G033082F01AtanP4 : Rat := ((11866125851933551214661436895314254316001425069322484705643173082871977109525910561 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G033082F01AtanP5 : Rat := ((3916392296847381520528575201575980483670718420787221340274715726779889426562201639737014193218526479049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G033082F01AtanP6 : Rat := ((1292597838097781881719811480587246111645669788799988554914475827314978431566905718556106122087752465937589831351384773867441 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G033082F01AtanH6_exact : hsum (-q11EdgeS001G033082F01AtanDown ^ 2) 6 0 = q11EdgeS001G033082F01AtanH6 := by
  have hBridge1 : q11EdgeS001G033082F01AtanDown = N3.frac (18167225997) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18167225997 : Int) * (18167225997 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (330048100426072644009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G033082F01AtanDown * q11EdgeS001G033082F01AtanDown) = N3.frac (330048100426072644009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F01AtanDown ^ 2) = (q11EdgeS001G033082F01AtanDown * q11EdgeS001G033082F01AtanDown) := pow_two q11EdgeS001G033082F01AtanDown
  have hBridge8 : (q11EdgeS001G033082F01AtanDown ^ 2) = N3.frac (330048100426072644009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082F01AtanDown ^ 2)) = N3.frac (-330048100426072644009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (330048100426072644009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G033082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G033082F01AtanH5_exact : hsum (-q11EdgeS001G033082F01AtanDown ^ 2) 5 1 = q11EdgeS001G033082F01AtanH5 := by
  have hBridge1 : q11EdgeS001G033082F01AtanDown = N3.frac (18167225997) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18167225997 : Int) * (18167225997 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (330048100426072644009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G033082F01AtanDown * q11EdgeS001G033082F01AtanDown) = N3.frac (330048100426072644009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F01AtanDown ^ 2) = (q11EdgeS001G033082F01AtanDown * q11EdgeS001G033082F01AtanDown) := pow_two q11EdgeS001G033082F01AtanDown
  have hBridge8 : (q11EdgeS001G033082F01AtanDown ^ 2) = N3.frac (330048100426072644009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082F01AtanDown ^ 2)) = N3.frac (-330048100426072644009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (330048100426072644009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-330048100426072644009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G033082F01AtanDown ^ 2)) * q11EdgeS001G033082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G033082F01AtanDown ^ 2)) * q11EdgeS001G033082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G033082F01AtanDown ^ 2)) * q11EdgeS001G033082F01AtanH6)) = q11EdgeS001G033082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082F01AtanDown ^ 2) 5 0 q11EdgeS001G033082F01AtanH6 q11EdgeS001G033082F01AtanH5 q11EdgeS001G033082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3d1891c33e4e0965 : q11EdgeS001G033082F01AtanH4 = N3.frac (3321575571036395576645903) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G033082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F01AtanH4_exact : hsum (-q11EdgeS001G033082F01AtanDown ^ 2) 4 2 = q11EdgeS001G033082F01AtanH4 := by
  have hBridge1 : q11EdgeS001G033082F01AtanDown = N3.frac (18167225997) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18167225997 : Int) * (18167225997 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (330048100426072644009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G033082F01AtanDown * q11EdgeS001G033082F01AtanDown) = N3.frac (330048100426072644009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F01AtanDown ^ 2) = (q11EdgeS001G033082F01AtanDown * q11EdgeS001G033082F01AtanDown) := pow_two q11EdgeS001G033082F01AtanDown
  have hBridge8 : (q11EdgeS001G033082F01AtanDown ^ 2) = N3.frac (330048100426072644009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082F01AtanDown ^ 2)) = N3.frac (-330048100426072644009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (330048100426072644009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082F01AtanH4 = N3.frac (3321575571036395576645903) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3d1891c33e4e0965
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-330048100426072644009 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-330048100426072644009 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G033082F01AtanDown ^ 2)) * q11EdgeS001G033082F01AtanH5) = N3.frac (-330048100426072644009) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-330048100426072644009 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3321575571036395576645903 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G033082F01AtanDown ^ 2)) * q11EdgeS001G033082F01AtanH5)) = N3.frac (3321575571036395576645903) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3321575571036395576645903 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3321575571036395576645903 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G033082F01AtanDown ^ 2)) * q11EdgeS001G033082F01AtanH5)) = q11EdgeS001G033082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082F01AtanDown ^ 2) 4 1 q11EdgeS001G033082F01AtanH5 q11EdgeS001G033082F01AtanH4 q11EdgeS001G033082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d5ba8ce2da7e7650 : q11EdgeS001G033082F01AtanH3 = N3.frac (1003929713670162926360896326931165091044323465975) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G033082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F01AtanH3_exact : hsum (-q11EdgeS001G033082F01AtanDown ^ 2) 3 3 = q11EdgeS001G033082F01AtanH3 := by
  have hBridge1 : q11EdgeS001G033082F01AtanDown = N3.frac (18167225997) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18167225997 : Int) * (18167225997 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (330048100426072644009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G033082F01AtanDown * q11EdgeS001G033082F01AtanDown) = N3.frac (330048100426072644009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F01AtanDown ^ 2) = (q11EdgeS001G033082F01AtanDown * q11EdgeS001G033082F01AtanDown) := pow_two q11EdgeS001G033082F01AtanDown
  have hBridge8 : (q11EdgeS001G033082F01AtanDown ^ 2) = N3.frac (330048100426072644009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082F01AtanDown ^ 2)) = N3.frac (-330048100426072644009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (330048100426072644009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082F01AtanH3 = N3.frac (1003929713670162926360896326931165091044323465975) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d5ba8ce2da7e7650
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082F01AtanH4 = N3.frac (3321575571036395576645903) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3d1891c33e4e0965
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-330048100426072644009 : Int) * (3321575571036395576645903 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-121808856404689986305285080182783567018593903 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082F01AtanDown ^ 2)) * q11EdgeS001G033082F01AtanH4) = N3.frac (-121808856404689986305285080182783567018593903) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-121808856404689986305285080182783567018593903 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1003929713670162926360896326931165091044323465975 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G033082F01AtanDown ^ 2)) * q11EdgeS001G033082F01AtanH4)) = N3.frac (1003929713670162926360896326931165091044323465975) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1003929713670162926360896326931165091044323465975 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1003929713670162926360896326931165091044323465975 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G033082F01AtanDown ^ 2)) * q11EdgeS001G033082F01AtanH4)) = q11EdgeS001G033082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082F01AtanDown ^ 2) 3 2 q11EdgeS001G033082F01AtanH4 q11EdgeS001G033082F01AtanH3 q11EdgeS001G033082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8dbdaf6e8924da35 : q11EdgeS001G033082F01AtanH2 = N3.frac (2124081149336703005089712313699478810696700543633406061471764404934714293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G033082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F01AtanH2_exact : hsum (-q11EdgeS001G033082F01AtanDown ^ 2) 2 4 = q11EdgeS001G033082F01AtanH2 := by
  have hBridge1 : q11EdgeS001G033082F01AtanDown = N3.frac (18167225997) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18167225997 : Int) * (18167225997 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (330048100426072644009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G033082F01AtanDown * q11EdgeS001G033082F01AtanDown) = N3.frac (330048100426072644009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F01AtanDown ^ 2) = (q11EdgeS001G033082F01AtanDown * q11EdgeS001G033082F01AtanDown) := pow_two q11EdgeS001G033082F01AtanDown
  have hBridge8 : (q11EdgeS001G033082F01AtanDown ^ 2) = N3.frac (330048100426072644009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082F01AtanDown ^ 2)) = N3.frac (-330048100426072644009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (330048100426072644009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082F01AtanH2 = N3.frac (2124081149336703005089712313699478810696700543633406061471764404934714293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8dbdaf6e8924da35
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082F01AtanH3 = N3.frac (1003929713670162926360896326931165091044323465975) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d5ba8ce2da7e7650
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-330048100426072644009 : Int) * (1003929713670162926360896326931165091044323465975 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-331345094958128288038498376369005731648203959014599503658611199093775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082F01AtanDown ^ 2)) * q11EdgeS001G033082F01AtanH3) = N3.frac (-331345094958128288038498376369005731648203959014599503658611199093775) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-331345094958128288038498376369005731648203959014599503658611199093775 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2124081149336703005089712313699478810696700543633406061471764404934714293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G033082F01AtanDown ^ 2)) * q11EdgeS001G033082F01AtanH3)) = N3.frac (2124081149336703005089712313699478810696700543633406061471764404934714293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2124081149336703005089712313699478810696700543633406061471764404934714293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2124081149336703005089712313699478810696700543633406061471764404934714293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G033082F01AtanDown ^ 2)) * q11EdgeS001G033082F01AtanH3)) = q11EdgeS001G033082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082F01AtanDown ^ 2) 2 3 q11EdgeS001G033082F01AtanH3 q11EdgeS001G033082F01AtanH2 q11EdgeS001G033082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5e8f251d22769242 : q11EdgeS001G033082F01AtanH1 = N3.frac (3210221106394962954726442969280107585465112175695992869525821146900707329707722373545427786695049) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G033082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F01AtanH1_exact : hsum (-q11EdgeS001G033082F01AtanDown ^ 2) 1 5 = q11EdgeS001G033082F01AtanH1 := by
  have hBridge1 : q11EdgeS001G033082F01AtanDown = N3.frac (18167225997) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18167225997 : Int) * (18167225997 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (330048100426072644009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G033082F01AtanDown * q11EdgeS001G033082F01AtanDown) = N3.frac (330048100426072644009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F01AtanDown ^ 2) = (q11EdgeS001G033082F01AtanDown * q11EdgeS001G033082F01AtanDown) := pow_two q11EdgeS001G033082F01AtanDown
  have hBridge8 : (q11EdgeS001G033082F01AtanDown ^ 2) = N3.frac (330048100426072644009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082F01AtanDown ^ 2)) = N3.frac (-330048100426072644009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (330048100426072644009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082F01AtanH1 = N3.frac (3210221106394962954726442969280107585465112175695992869525821146900707329707722373545427786695049) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5e8f251d22769242
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082F01AtanH2 = N3.frac (2124081149336703005089712313699478810696700543633406061471764404934714293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8dbdaf6e8924da35
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-330048100426072644009 : Int) * (2124081149336703005089712313699478810696700543633406061471764404934714293 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-701048948489407958481714504648466462203807459813986759115632037725934922356359545847513120637 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082F01AtanDown ^ 2)) * q11EdgeS001G033082F01AtanH2) = N3.frac (-701048948489407958481714504648466462203807459813986759115632037725934922356359545847513120637) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-701048948489407958481714504648466462203807459813986759115632037725934922356359545847513120637 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3210221106394962954726442969280107585465112175695992869525821146900707329707722373545427786695049 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G033082F01AtanDown ^ 2)) * q11EdgeS001G033082F01AtanH2)) = N3.frac (3210221106394962954726442969280107585465112175695992869525821146900707329707722373545427786695049) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3210221106394962954726442969280107585465112175695992869525821146900707329707722373545427786695049 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3210221106394962954726442969280107585465112175695992869525821146900707329707722373545427786695049 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G033082F01AtanDown ^ 2)) * q11EdgeS001G033082F01AtanH2)) = q11EdgeS001G033082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082F01AtanDown ^ 2) 1 4 q11EdgeS001G033082F01AtanH2 q11EdgeS001G033082F01AtanH1 q11EdgeS001G033082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fb9f5d5cca5824e6 : q11EdgeS001G033082F01AtanH0 = N3.frac (970512256886455520201411198838828924025295684926887797262604244346554692142696957301088515823841744131339634881420009093) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G033082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F01AtanH0_exact : hsum (-q11EdgeS001G033082F01AtanDown ^ 2) 0 6 = q11EdgeS001G033082F01AtanH0 := by
  have hBridge1 : q11EdgeS001G033082F01AtanDown = N3.frac (18167225997) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18167225997 : Int) * (18167225997 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (330048100426072644009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G033082F01AtanDown * q11EdgeS001G033082F01AtanDown) = N3.frac (330048100426072644009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F01AtanDown ^ 2) = (q11EdgeS001G033082F01AtanDown * q11EdgeS001G033082F01AtanDown) := pow_two q11EdgeS001G033082F01AtanDown
  have hBridge8 : (q11EdgeS001G033082F01AtanDown ^ 2) = N3.frac (330048100426072644009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082F01AtanDown ^ 2)) = N3.frac (-330048100426072644009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (330048100426072644009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082F01AtanH0 = N3.frac (970512256886455520201411198838828924025295684926887797262604244346554692142696957301088515823841744131339634881420009093) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fb9f5d5cca5824e6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082F01AtanH1 = N3.frac (3210221106394962954726442969280107585465112175695992869525821146900707329707722373545427786695049) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5e8f251d22769242
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-330048100426072644009 : Int) * (3210221106394962954726442969280107585465112175695992869525821146900707329707722373545427786695049 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-353175792704447589144349228709720131869090697380808635641705134059892306994312164159004696522577258135678799739937147 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082F01AtanDown ^ 2)) * q11EdgeS001G033082F01AtanH1) = N3.frac (-353175792704447589144349228709720131869090697380808635641705134059892306994312164159004696522577258135678799739937147) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-353175792704447589144349228709720131869090697380808635641705134059892306994312164159004696522577258135678799739937147 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970512256886455520201411198838828924025295684926887797262604244346554692142696957301088515823841744131339634881420009093 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G033082F01AtanDown ^ 2)) * q11EdgeS001G033082F01AtanH1)) = N3.frac (970512256886455520201411198838828924025295684926887797262604244346554692142696957301088515823841744131339634881420009093) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970512256886455520201411198838828924025295684926887797262604244346554692142696957301088515823841744131339634881420009093 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970512256886455520201411198838828924025295684926887797262604244346554692142696957301088515823841744131339634881420009093 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G033082F01AtanDown ^ 2)) * q11EdgeS001G033082F01AtanH1)) = q11EdgeS001G033082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082F01AtanDown ^ 2) 0 5 q11EdgeS001G033082F01AtanH1 q11EdgeS001G033082F01AtanH0 q11EdgeS001G033082F01AtanH1_exact hBridge33
theorem q11EdgeS001G033082F01AtanP0_exact : (q11EdgeS001G033082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G033082F01AtanP0 := by
  have hBridge1 : q11EdgeS001G033082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G033082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3a73437b3ed33a92 : q11EdgeS001G033082F01AtanP1 = N3.frac (330048100426072644009) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G033082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F01AtanP1_exact : (q11EdgeS001G033082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G033082F01AtanP1 := by
  have hBridge1 : q11EdgeS001G033082F01AtanP1 = N3.frac (330048100426072644009) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3a73437b3ed33a92
  have hBridge2 : q11EdgeS001G033082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G033082F01AtanDown = N3.frac (18167225997) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18167225997 : Int) * (18167225997 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (330048100426072644009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G033082F01AtanDown * q11EdgeS001G033082F01AtanDown) = N3.frac (330048100426072644009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082F01AtanDown ^ 2) = (q11EdgeS001G033082F01AtanDown * q11EdgeS001G033082F01AtanDown) := pow_two q11EdgeS001G033082F01AtanDown
  have hBridge10 : (q11EdgeS001G033082F01AtanDown ^ 2) = N3.frac (330048100426072644009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (330048100426072644009 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (330048100426072644009 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082F01AtanP0 * (q11EdgeS001G033082F01AtanDown ^ 2)) = N3.frac (330048100426072644009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (330048100426072644009 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (330048100426072644009 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082F01AtanP0 * (q11EdgeS001G033082F01AtanDown ^ 2)) = q11EdgeS001G033082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082F01AtanDown ^ 2) 0 q11EdgeS001G033082F01AtanP0 q11EdgeS001G033082F01AtanP1 q11EdgeS001G033082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3faf1d900b7e7565 : q11EdgeS001G033082F01AtanP2 = N3.frac (108931748594858933415831563772820043592081) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G033082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F01AtanP2_exact : (q11EdgeS001G033082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G033082F01AtanP2 := by
  have hBridge1 : q11EdgeS001G033082F01AtanP2 = N3.frac (108931748594858933415831563772820043592081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3faf1d900b7e7565
  have hBridge2 : q11EdgeS001G033082F01AtanP1 = N3.frac (330048100426072644009) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3a73437b3ed33a92
  have hBridge3 : q11EdgeS001G033082F01AtanDown = N3.frac (18167225997) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18167225997 : Int) * (18167225997 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (330048100426072644009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G033082F01AtanDown * q11EdgeS001G033082F01AtanDown) = N3.frac (330048100426072644009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082F01AtanDown ^ 2) = (q11EdgeS001G033082F01AtanDown * q11EdgeS001G033082F01AtanDown) := pow_two q11EdgeS001G033082F01AtanDown
  have hBridge10 : (q11EdgeS001G033082F01AtanDown ^ 2) = N3.frac (330048100426072644009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (330048100426072644009 : Int) * (330048100426072644009 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (108931748594858933415831563772820043592081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082F01AtanP1 * (q11EdgeS001G033082F01AtanDown ^ 2)) = N3.frac (108931748594858933415831563772820043592081) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (108931748594858933415831563772820043592081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (108931748594858933415831563772820043592081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082F01AtanP1 * (q11EdgeS001G033082F01AtanDown ^ 2)) = q11EdgeS001G033082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082F01AtanDown ^ 2) 1 q11EdgeS001G033082F01AtanP1 q11EdgeS001G033082F01AtanP2 q11EdgeS001G033082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b5b59fc27b6c93b8 : q11EdgeS001G033082F01AtanP3 = N3.frac (35952716699823698882256933848105123265566044479528589524492729) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G033082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F01AtanP3_exact : (q11EdgeS001G033082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G033082F01AtanP3 := by
  have hBridge1 : q11EdgeS001G033082F01AtanP3 = N3.frac (35952716699823698882256933848105123265566044479528589524492729) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b5b59fc27b6c93b8
  have hBridge2 : q11EdgeS001G033082F01AtanP2 = N3.frac (108931748594858933415831563772820043592081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3faf1d900b7e7565
  have hBridge3 : q11EdgeS001G033082F01AtanDown = N3.frac (18167225997) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18167225997 : Int) * (18167225997 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (330048100426072644009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G033082F01AtanDown * q11EdgeS001G033082F01AtanDown) = N3.frac (330048100426072644009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082F01AtanDown ^ 2) = (q11EdgeS001G033082F01AtanDown * q11EdgeS001G033082F01AtanDown) := pow_two q11EdgeS001G033082F01AtanDown
  have hBridge10 : (q11EdgeS001G033082F01AtanDown ^ 2) = N3.frac (330048100426072644009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (108931748594858933415831563772820043592081 : Int) * (330048100426072644009 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (35952716699823698882256933848105123265566044479528589524492729 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082F01AtanP2 * (q11EdgeS001G033082F01AtanDown ^ 2)) = N3.frac (35952716699823698882256933848105123265566044479528589524492729) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (35952716699823698882256933848105123265566044479528589524492729 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (35952716699823698882256933848105123265566044479528589524492729 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082F01AtanP2 * (q11EdgeS001G033082F01AtanDown ^ 2)) = q11EdgeS001G033082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082F01AtanDown ^ 2) 2 q11EdgeS001G033082F01AtanP2 q11EdgeS001G033082F01AtanP3 q11EdgeS001G033082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f653dd93c666616e : q11EdgeS001G033082F01AtanP4 = N3.frac (11866125851933551214661436895314254316001425069322484705643173082871977109525910561) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G033082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F01AtanP4_exact : (q11EdgeS001G033082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G033082F01AtanP4 := by
  have hBridge1 : q11EdgeS001G033082F01AtanP4 = N3.frac (11866125851933551214661436895314254316001425069322484705643173082871977109525910561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f653dd93c666616e
  have hBridge2 : q11EdgeS001G033082F01AtanP3 = N3.frac (35952716699823698882256933848105123265566044479528589524492729) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b5b59fc27b6c93b8
  have hBridge3 : q11EdgeS001G033082F01AtanDown = N3.frac (18167225997) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18167225997 : Int) * (18167225997 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (330048100426072644009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G033082F01AtanDown * q11EdgeS001G033082F01AtanDown) = N3.frac (330048100426072644009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082F01AtanDown ^ 2) = (q11EdgeS001G033082F01AtanDown * q11EdgeS001G033082F01AtanDown) := pow_two q11EdgeS001G033082F01AtanDown
  have hBridge10 : (q11EdgeS001G033082F01AtanDown ^ 2) = N3.frac (330048100426072644009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (35952716699823698882256933848105123265566044479528589524492729 : Int) * (330048100426072644009 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (11866125851933551214661436895314254316001425069322484705643173082871977109525910561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082F01AtanP3 * (q11EdgeS001G033082F01AtanDown ^ 2)) = N3.frac (11866125851933551214661436895314254316001425069322484705643173082871977109525910561) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11866125851933551214661436895314254316001425069322484705643173082871977109525910561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (11866125851933551214661436895314254316001425069322484705643173082871977109525910561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082F01AtanP3 * (q11EdgeS001G033082F01AtanDown ^ 2)) = q11EdgeS001G033082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082F01AtanDown ^ 2) 3 q11EdgeS001G033082F01AtanP3 q11EdgeS001G033082F01AtanP4 q11EdgeS001G033082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a260787eb1439710 : q11EdgeS001G033082F01AtanP5 = N3.frac (3916392296847381520528575201575980483670718420787221340274715726779889426562201639737014193218526479049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G033082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F01AtanP5_exact : (q11EdgeS001G033082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G033082F01AtanP5 := by
  have hBridge1 : q11EdgeS001G033082F01AtanP5 = N3.frac (3916392296847381520528575201575980483670718420787221340274715726779889426562201639737014193218526479049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a260787eb1439710
  have hBridge2 : q11EdgeS001G033082F01AtanP4 = N3.frac (11866125851933551214661436895314254316001425069322484705643173082871977109525910561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f653dd93c666616e
  have hBridge3 : q11EdgeS001G033082F01AtanDown = N3.frac (18167225997) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18167225997 : Int) * (18167225997 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (330048100426072644009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G033082F01AtanDown * q11EdgeS001G033082F01AtanDown) = N3.frac (330048100426072644009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082F01AtanDown ^ 2) = (q11EdgeS001G033082F01AtanDown * q11EdgeS001G033082F01AtanDown) := pow_two q11EdgeS001G033082F01AtanDown
  have hBridge10 : (q11EdgeS001G033082F01AtanDown ^ 2) = N3.frac (330048100426072644009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11866125851933551214661436895314254316001425069322484705643173082871977109525910561 : Int) * (330048100426072644009 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (3916392296847381520528575201575980483670718420787221340274715726779889426562201639737014193218526479049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082F01AtanP4 * (q11EdgeS001G033082F01AtanDown ^ 2)) = N3.frac (3916392296847381520528575201575980483670718420787221340274715726779889426562201639737014193218526479049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3916392296847381520528575201575980483670718420787221340274715726779889426562201639737014193218526479049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (3916392296847381520528575201575980483670718420787221340274715726779889426562201639737014193218526479049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082F01AtanP4 * (q11EdgeS001G033082F01AtanDown ^ 2)) = q11EdgeS001G033082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082F01AtanDown ^ 2) 4 q11EdgeS001G033082F01AtanP4 q11EdgeS001G033082F01AtanP5 q11EdgeS001G033082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3f555d1828126015 : q11EdgeS001G033082F01AtanP6 = N3.frac (1292597838097781881719811480587246111645669788799988554914475827314978431566905718556106122087752465937589831351384773867441) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G033082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F01AtanP6_exact : (q11EdgeS001G033082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G033082F01AtanP6 := by
  have hBridge1 : q11EdgeS001G033082F01AtanP6 = N3.frac (1292597838097781881719811480587246111645669788799988554914475827314978431566905718556106122087752465937589831351384773867441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3f555d1828126015
  have hBridge2 : q11EdgeS001G033082F01AtanP5 = N3.frac (3916392296847381520528575201575980483670718420787221340274715726779889426562201639737014193218526479049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a260787eb1439710
  have hBridge3 : q11EdgeS001G033082F01AtanDown = N3.frac (18167225997) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18167225997 : Int) * (18167225997 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (330048100426072644009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G033082F01AtanDown * q11EdgeS001G033082F01AtanDown) = N3.frac (330048100426072644009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082F01AtanDown ^ 2) = (q11EdgeS001G033082F01AtanDown * q11EdgeS001G033082F01AtanDown) := pow_two q11EdgeS001G033082F01AtanDown
  have hBridge10 : (q11EdgeS001G033082F01AtanDown ^ 2) = N3.frac (330048100426072644009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3916392296847381520528575201575980483670718420787221340274715726779889426562201639737014193218526479049 : Int) * (330048100426072644009 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1292597838097781881719811480587246111645669788799988554914475827314978431566905718556106122087752465937589831351384773867441 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082F01AtanP5 * (q11EdgeS001G033082F01AtanDown ^ 2)) = N3.frac (1292597838097781881719811480587246111645669788799988554914475827314978431566905718556106122087752465937589831351384773867441) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1292597838097781881719811480587246111645669788799988554914475827314978431566905718556106122087752465937589831351384773867441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1292597838097781881719811480587246111645669788799988554914475827314978431566905718556106122087752465937589831351384773867441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082F01AtanP5 * (q11EdgeS001G033082F01AtanDown ^ 2)) = q11EdgeS001G033082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082F01AtanDown ^ 2) 5 q11EdgeS001G033082F01AtanP5 q11EdgeS001G033082F01AtanP6 q11EdgeS001G033082F01AtanP5_exact hBridge19
def q11EdgeS001G033082F01AtanSeries : QI := ⟨((69274381576973312913143737891123332812704392316713976967973489336625228546906709164669110594088918844648467938005822846857529073001911151345590627832011267 : Rat) / (5005 * 2 ^ 507)), ((69274381578880582400748477220938249257861391267905554943459522568090264185585984383607592761546816084449890849769005592953023014903764973815995629899507197 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS001G033082F01AtanShifted : QI := ⟨((69274381576973312913143737891123332812704392316713976967973489336625228546906709164669110594088918844648467938005822846857529073001911151345590627832011267 : Rat) / (5005 * 2 ^ 507)), ((69274381578880582400748477220938249257861391267905554943459522568090264185585984383607592761546816084449890849769005592953023014903764973815995629899507197 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS001G033082F01AtanPositive : QI := ⟨((61507941305837654174717084140097863476115166304740303886424648867772711816758355577016506784655114205981142933377861257147293490630940749606553962418305214205128769889719 : Rat) / (95462799072265625 * 2 ^ 507)), ((61507941305874032453412954808986486486429788195534480819329204780426638299385311641798153855427310990458443838061957001133064940072836315439209482251589134894300025756233 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS001G033082F01AtanValue : QI := ⟨((1690787591719 : Rat) / 1099511627776), ((1690787591721 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_553658ef621cf1a7 : q11EdgeS001G033082F01AtanSeries.lo = N3.frac (69274381576973312913143737891123332812704392316713976967973489336625228546906709164669110594088918844648467938005822846857529073001911151345590627832011267) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G033082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1f888f6121b73acc : q11EdgeS001G033082F01AtanSeries.hi = N3.frac (69274381578880582400748477220938249257861391267905554943459522568090264185585984383607592761546816084449890849769005592953023014903764973815995629899507197) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G033082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F01AtanSeries_exact : atser q11EdgeS001G033082F01AtanRatio = q11EdgeS001G033082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G033082F01AtanRatio q11EdgeS001G033082F01AtanDown q11EdgeS001G033082F01AtanUp q11EdgeS001G033082F01AtanH0 q11EdgeS001G033082F01AtanP6 q11EdgeS001G033082F01AtanSeries
    q11EdgeS001G033082F01AtanDown_exact q11EdgeS001G033082F01AtanUp_exact q11EdgeS001G033082F01AtanH0_exact q11EdgeS001G033082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082F01AtanDown = N3.frac (18167225997) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G033082F01AtanUp = N3.frac (36334451995) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G033082F01AtanH0 = N3.frac (970512256886455520201411198838828924025295684926887797262604244346554692142696957301088515823841744131339634881420009093) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fb9f5d5cca5824e6
  have hBridge7 : q11EdgeS001G033082F01AtanP6 = N3.frac (1292597838097781881719811480587246111645669788799988554914475827314978431566905718556106122087752465937589831351384773867441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3f555d1828126015
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (18167225997 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18167225997 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G033082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (18167225997 : Int) * (970512256886455520201411198838828924025295684926887797262604244346554692142696957301088515823841744131339634881420009093 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (17631515503714757003787236207631709041587889652815677034731249263815268680477135796373134241073043606396695597254221601470325990721 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G033082F01AtanDown * q11EdgeS001G033082F01AtanH0) = N3.frac (17631515503714757003787236207631709041587889652815677034731249263815268680477135796373134241073043606396695597254221601470325990721) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (18167225997 : Int) * (1292597838097781881719811480587246111645669788799988554914475827314978431566905718556106122087752465937589831351384773867441 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (23482917047956020029615738200063678386126376639564651508144727361624758869456575015000456444283472514482238963649723105754540367063677 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G033082F01AtanDown * q11EdgeS001G033082F01AtanP6) = N3.frac (23482917047956020029615738200063678386126376639564651508144727361624758869456575015000456444283472514482238963649723105754540367063677) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (23482917047956020029615738200063678386126376639564651508144727361624758869456575015000456444283472514482238963649723105754540367063677 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (23482917047956020029615738200063678386126376639564651508144727361624758869456575015000456444283472514482238963649723105754540367063677 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G033082F01AtanDown * q11EdgeS001G033082F01AtanP6) / (13 : Rat)) = N3.frac (23482917047956020029615738200063678386126376639564651508144727361624758869456575015000456444283472514482238963649723105754540367063677) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((17631515503714757003787236207631709041587889652815677034731249263815268680477135796373134241073043606396695597254221601470325990721 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (23482917047956020029615738200063678386126376639564651508144727361624758869456575015000456444283472514482238963649723105754540367063677 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (69274381576973312913143737891123332812704392316713976967973489336625228546906709164669110594088918844648467938005822846857529073001911151345590627832011267 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G033082F01AtanDown * q11EdgeS001G033082F01AtanH0) - ((q11EdgeS001G033082F01AtanDown * q11EdgeS001G033082F01AtanP6) / (13 : Rat))) = N3.frac (69274381576973312913143737891123332812704392316713976967973489336625228546906709164669110594088918844648467938005822846857529073001911151345590627832011267) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((17631515503714757003787236207631709041587889652815677034731249263815268680477135796373134241073043606396695597254221601470325990721 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (23482917047956020029615738200063678386126376639564651508144727361624758869456575015000456444283472514482238963649723105754540367063677 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (69274381576973312931225584018049468235508510730763009325290799349090010208178149233120174923570481606198819400104096683008853075012197942776586710471042557 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G033082F01AtanDown * q11EdgeS001G033082F01AtanH0) + ((q11EdgeS001G033082F01AtanDown * q11EdgeS001G033082F01AtanP6) / (13 : Rat))) = N3.frac (69274381576973312931225584018049468235508510730763009325290799349090010208178149233120174923570481606198819400104096683008853075012197942776586710471042557) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((36334451995 : Int) * 549755813888 - (18167225997 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G033082F01AtanUp - q11EdgeS001G033082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((69274381576973312931225584018049468235508510730763009325290799349090010208178149233120174923570481606198819400104096683008853075012197942776586710471042557 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (69274381578880582400748477220938249257861391267905554943459522568090264185585984383607592761546816084449890849769005592953023014903764973815995629899507197 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G033082F01AtanDown * q11EdgeS001G033082F01AtanH0) + ((q11EdgeS001G033082F01AtanDown * q11EdgeS001G033082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G033082F01AtanUp - q11EdgeS001G033082F01AtanDown)) = N3.frac (69274381578880582400748477220938249257861391267905554943459522568090264185585984383607592761546816084449890849769005592953023014903764973815995629899507197) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G033082F01AtanSeries.lo = N3.frac (69274381576973312913143737891123332812704392316713976967973489336625228546906709164669110594088918844648467938005822846857529073001911151345590627832011267) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_553658ef621cf1a7
  have hBridge52 : q11EdgeS001G033082F01AtanSeries.hi = N3.frac (69274381578880582400748477220938249257861391267905554943459522568090264185585984383607592761546816084449890849769005592953023014903764973815995629899507197) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1f888f6121b73acc
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (69274381576973312913143737891123332812704392316713976967973489336625228546906709164669110594088918844648467938005822846857529073001911151345590627832011267 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (69274381576973312913143737891123332812704392316713976967973489336625228546906709164669110594088918844648467938005822846857529073001911151345590627832011267 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G033082F01AtanDown * q11EdgeS001G033082F01AtanH0) - ((q11EdgeS001G033082F01AtanDown * q11EdgeS001G033082F01AtanP6) / (13 : Rat))) = q11EdgeS001G033082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (69274381578880582400748477220938249257861391267905554943459522568090264185585984383607592761546816084449890849769005592953023014903764973815995629899507197 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (69274381578880582400748477220938249257861391267905554943459522568090264185585984383607592761546816084449890849769005592953023014903764973815995629899507197 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G033082F01AtanDown * q11EdgeS001G033082F01AtanH0) + ((q11EdgeS001G033082F01AtanDown * q11EdgeS001G033082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G033082F01AtanUp - q11EdgeS001G033082F01AtanDown)) = q11EdgeS001G033082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_14c866932591e340 : q11EdgeS001G033082F01AtanShifted.lo = N3.frac (69274381576973312913143737891123332812704392316713976967973489336625228546906709164669110594088918844648467938005822846857529073001911151345590627832011267) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G033082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ba333518efd4068a : q11EdgeS001G033082F01AtanShifted.hi = N3.frac (69274381578880582400748477220938249257861391267905554943459522568090264185585984383607592761546816084449890849769005592953023014903764973815995629899507197) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G033082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F01AtanShifted_exact : atanS q11EdgeS001G033082F01AtanReduced = q11EdgeS001G033082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G033082F01AtanReduced q11EdgeS001G033082F01AtanRatio q11EdgeS001G033082F01AtanIndex q11EdgeS001G033082F01AtanSeries q11EdgeS001G033082F01AtanShifted
    q11EdgeS001G033082F01AtanIndex_exact q11EdgeS001G033082F01AtanRatio_exact q11EdgeS001G033082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082F01AtanSeries.lo = N3.frac (69274381576973312913143737891123332812704392316713976967973489336625228546906709164669110594088918844648467938005822846857529073001911151345590627832011267) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_553658ef621cf1a7
  have hBridge5 : q11EdgeS001G033082F01AtanSeries.hi = N3.frac (69274381578880582400748477220938249257861391267905554943459522568090264185585984383607592761546816084449890849769005592953023014903764973815995629899507197) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1f888f6121b73acc
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (69274381576973312913143737891123332812704392316713976967973489336625228546906709164669110594088918844648467938005822846857529073001911151345590627832011267 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (69274381576973312913143737891123332812704392316713976967973489336625228546906709164669110594088918844648467938005822846857529073001911151345590627832011267 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G033082F01AtanSeries.lo) = N3.frac (69274381576973312913143737891123332812704392316713976967973489336625228546906709164669110594088918844648467938005822846857529073001911151345590627832011267) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (69274381578880582400748477220938249257861391267905554943459522568090264185585984383607592761546816084449890849769005592953023014903764973815995629899507197 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (69274381578880582400748477220938249257861391267905554943459522568090264185585984383607592761546816084449890849769005592953023014903764973815995629899507197 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G033082F01AtanSeries.hi) = N3.frac (69274381578880582400748477220938249257861391267905554943459522568090264185585984383607592761546816084449890849769005592953023014903764973815995629899507197) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G033082F01AtanShifted.lo = N3.frac (69274381576973312913143737891123332812704392316713976967973489336625228546906709164669110594088918844648467938005822846857529073001911151345590627832011267) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_14c866932591e340
  have hBridge17 : q11EdgeS001G033082F01AtanShifted.hi = N3.frac (69274381578880582400748477220938249257861391267905554943459522568090264185585984383607592761546816084449890849769005592953023014903764973815995629899507197) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ba333518efd4068a
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (69274381576973312913143737891123332812704392316713976967973489336625228546906709164669110594088918844648467938005822846857529073001911151345590627832011267 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (69274381576973312913143737891123332812704392316713976967973489336625228546906709164669110594088918844648467938005822846857529073001911151345590627832011267 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G033082F01AtanSeries.lo) = q11EdgeS001G033082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (69274381578880582400748477220938249257861391267905554943459522568090264185585984383607592761546816084449890849769005592953023014903764973815995629899507197 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (69274381578880582400748477220938249257861391267905554943459522568090264185585984383607592761546816084449890849769005592953023014903764973815995629899507197 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G033082F01AtanSeries.hi) = q11EdgeS001G033082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G033082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_eff0d9c5e1dd3f22 : q11EdgeS001G033082F01AtanPositive.lo = N3.frac (61507941305837654174717084140097863476115166304740303886424648867772711816758355577016506784655114205981142933377861257147293490630940749606553962418305214205128769889719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G033082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b78d56afdbbe3297 : q11EdgeS001G033082F01AtanPositive.hi = N3.frac (61507941305874032453412954808986486486429788195534480819329204780426638299385311641798153855427310990458443838061957001133064940072836315439209482251589134894300025756233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G033082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F01AtanPositive_exact : atanP q11EdgeS001G033082F01AtanMagnitude = q11EdgeS001G033082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G033082F01AtanMagnitude q11EdgeS001G033082F01AtanReduced q11EdgeS001G033082F01AtanShifted q11EdgeS001G033082F01AtanPositive
    q11EdgeS001G033082F01AtanReduced_exact q11EdgeS001G033082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082F01AtanMagnitude = N3.frac (19553493877530123795829) (646164594050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (646164594050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 646164594049999999999 rfl
  have hInt7 : (1 : Int) * 646164594050000000000 < (19553493877530123795829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18907329283480123795828 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G033082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G033082F01AtanShifted.lo = N3.frac (69274381576973312913143737891123332812704392316713976967973489336625228546906709164669110594088918844648467938005822846857529073001911151345590627832011267) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_14c866932591e340
  have hBridge24 : q11EdgeS001G033082F01AtanShifted.hi = N3.frac (69274381578880582400748477220938249257861391267905554943459522568090264185585984383607592761546816084449890849769005592953023014903764973815995629899507197) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ba333518efd4068a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (69274381578880582400748477220938249257861391267905554943459522568090264185585984383607592761546816084449890849769005592953023014903764973815995629899507197 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (61507941305837654174717084140097863476115166304740303886424648867772711816758355577016506784655114205981142933377861257147293490630940749606553962418305214205128769889719 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G033082F01AtanShifted.hi) = N3.frac (61507941305837654174717084140097863476115166304740303886424648867772711816758355577016506784655114205981142933377861257147293490630940749606553962418305214205128769889719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (69274381576973312913143737891123332812704392316713976967973489336625228546906709164669110594088918844648467938005822846857529073001911151345590627832011267 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (61507941305874032453412954808986486486429788195534480819329204780426638299385311641798153855427310990458443838061957001133064940072836315439209482251589134894300025756233 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G033082F01AtanShifted.lo) = N3.frac (61507941305874032453412954808986486486429788195534480819329204780426638299385311641798153855427310990458443838061957001133064940072836315439209482251589134894300025756233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G033082F01AtanPositive.lo = N3.frac (61507941305837654174717084140097863476115166304740303886424648867772711816758355577016506784655114205981142933377861257147293490630940749606553962418305214205128769889719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eff0d9c5e1dd3f22
  have hBridge46 : q11EdgeS001G033082F01AtanPositive.hi = N3.frac (61507941305874032453412954808986486486429788195534480819329204780426638299385311641798153855427310990458443838061957001133064940072836315439209482251589134894300025756233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b78d56afdbbe3297
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (61507941305837654174717084140097863476115166304740303886424648867772711816758355577016506784655114205981142933377861257147293490630940749606553962418305214205128769889719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (61507941305837654174717084140097863476115166304740303886424648867772711816758355577016506784655114205981142933377861257147293490630940749606553962418305214205128769889719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G033082F01AtanShifted.hi) = q11EdgeS001G033082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (61507941305874032453412954808986486486429788195534480819329204780426638299385311641798153855427310990458443838061957001133064940072836315439209482251589134894300025756233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (61507941305874032453412954808986486486429788195534480819329204780426638299385311641798153855427310990458443838061957001133064940072836315439209482251589134894300025756233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G033082F01AtanShifted.lo) = q11EdgeS001G033082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G033082F01AtanValue_exact : atanI q11EdgeS001G033082F01AtanArgument = q11EdgeS001G033082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G033082F01AtanArgument q11EdgeS001G033082F01AtanMagnitude q11EdgeS001G033082F01AtanPositive q11EdgeS001G033082F01AtanValue
    q11EdgeS001G033082F01AtanMagnitude_exact q11EdgeS001G033082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082F01AtanArgument = N3.frac (19553493877530123795829) (646164594050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (646164594050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 646164594049999999999 rfl
  have hInt7 : (0 : Int) * 646164594050000000000 ≤ (19553493877530123795829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19553493877530123795829 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G033082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G033082F01AtanPositive.lo = N3.frac (61507941305837654174717084140097863476115166304740303886424648867772711816758355577016506784655114205981142933377861257147293490630940749606553962418305214205128769889719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eff0d9c5e1dd3f22
  have hBridge10 : q11EdgeS001G033082F01AtanPositive.hi = N3.frac (61507941305874032453412954808986486486429788195534480819329204780426638299385311641798153855427310990458443838061957001133064940072836315439209482251589134894300025756233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b78d56afdbbe3297
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1690787591719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (61507941305837654174717084140097863476115166304740303886424648867772711816758355577016506784655114205981142933377861257147293490630940749606553962418305214205128769889719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 35943858744339566465599914404374026154185209949743433602822568400300384576229194627192135818195631865282824555481793632095973907266437308503016174106291749133473697234944 rfl
  have hInt13 : (61507941305837654174717084140097863476115166304740303886424648867772711816758355577016506784655114205981142933377861257147293490630940749606553962418305214205128769889719 : Int) * 1099511627776 < ((1690787591719 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4054481081149178796646214581519855088110428332594308758905637891987578438920698310285322219136278062793805947590565145738821915517147633469418592946508250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS001G033082F01AtanPositive.lo) = N3.frac (1690787591719) 1099511627776 := root129_rdn_cert (1690787591719 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1690787591721 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (61507941305874032453412954808986486486429788195534480819329204780426638299385311641798153855427310990458443838061957001133064940072836315439209482251589134894300025756233 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 35943859343436562802657592336719297952957960547445098409618345179011068925183378484795037564893888969373728580838763413226658404142491795096037187571463023354471207927807 rfl
  have hInt17 : (61507941305874032453412954808986486486429788195534480819329204780426638299385311641798153855427310990458443838061957001133064940072836315439209482251589134894300025756233 : Int) * 1099511627776 ≤ (1690787591721 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4054480482052182459588536649174583289337677734892643952109861113276894089966514452682420472438020958702901922233595364608137418641093146876397579481336976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS001G033082F01AtanPositive.hi) = N3.frac (1690787591721) 1099511627776 := root129_rup_cert (1690787591721 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G033082F01AtanValue.lo = N3.frac (1690787591719) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G033082F01AtanValue.hi = N3.frac (1690787591721) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1690787591719 : Int) * 1099511627776 = (1690787591719 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G033082F01AtanPositive.lo) = q11EdgeS001G033082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1690787591721 : Int) * 1099511627776 = (1690787591721 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G033082F01AtanPositive.hi) = q11EdgeS001G033082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G033082F01 : EV := ⟨⟨((1765484843629 : Rat) / 1099511627776), ((882742421817 : Rat) / 549755813888)⟩, ⟨((2993051200423 : Rat) / 2199023255552), ((2993051200425 : Rat) / 2199023255552)⟩, ⟨((1690787591719 : Rat) / 1099511627776), ((1690787591721 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G033082F01AtU_exact : edge q11EdgeS001G033082F01U q11EdgeS001G033082Y = q11EdgeS001G033082F01 := by
  refine q11Edge082_exact q11EdgeS001G033082F01U q11EdgeS001G033082Y q11EdgeS001G033082F01LogArgument q11EdgeS001G033082F01AtanArgument q11EdgeS001G033082F01LogValue q11EdgeS001G033082F01AtanValue q11EdgeS001G033082F01
    q11EdgeS001G033082F01LogArgument_exact q11EdgeS001G033082F01AtanArgument_exact q11EdgeS001G033082F01LogValue_exact q11EdgeS001G033082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082F01U = N3.frac (19553493877530123795829) (5015923749837104605000) := rfl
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
  have hInt18 : (0 : Int) * 5015923749837104605000 ≤ (19553493877530123795829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19553493877530123795829 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G033082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003184749967420921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003184749967420920 rfl
  have hInt22 : (0 : Int) * 1003184749967420921 ≤ (129232918810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129232918810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G033082F01LogValue.lo = N3.frac (2993051200423) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G033082F01LogValue.hi = N3.frac (2993051200425) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2993051200423 : Int) * (2199023255552 : Int) = (2993051200423 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F01LogValue.lo) = N3.frac (2993051200423) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2993051200425 : Int) * (2199023255552 : Int) = (2993051200425 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F01LogValue.hi) = N3.frac (2993051200425) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G033082F01AtanValue.lo = N3.frac (1690787591719) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G033082F01AtanValue.hi = N3.frac (1690787591721) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2993051200423 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (794027944871 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F01LogValue.lo) - (1 : Rat)) = N3.frac (794027944871) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11030132973967385398172671016960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19553493877530123795829 : Int) * (794027944871 : Int) * (11030132973967385398172671016960000 : Int) = (15526020558622925162996314471743059 : Int) * 5015923749837104605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G033082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F01LogValue.lo) - (1 : Rat))) = N3.frac (15526020558622925162996314471743059) (11030132973967385398172671016960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003184749967420921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8617291385912019842322399232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (129232918810000000 : Int) * (1690787591719 : Int) * (8617291385912019842322399232 : Int) = (1707073559106069963549921875 : Int) * 1003184749967420921 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G033082Y * q11EdgeS001G033082F01AtanValue.lo) = N3.frac (1707073559106069963549921875) (8617291385912019842322399232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11030132973967385398172671016960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8617291385912019842322399232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11030132973967385398172671016960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((15526020558622925162996314471743059 : Int) * 8617291385912019842322399232 + (1707073559106069963549921875 : Int) * 11030132973967385398172671016960000) * (11030132973967385398172671016960000 : Int) = (17711074714278694716340214471743059 : Int) * 11030132973967385398172671016960000 * 8617291385912019842322399232 := rfl
  have hBridge57 : ((q11EdgeS001G033082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082F01AtanValue.lo)) = N3.frac (17711074714278694716340214471743059) (11030132973967385398172671016960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2993051200425 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (794027944873 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F01LogValue.hi) - (1 : Rat)) = N3.frac (794027944873) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11030132973967385398172671016960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19553493877530123795829 : Int) * (794027944873 : Int) * (11030132973967385398172671016960000 : Int) = (15526020558662032150751374719334717 : Int) * 5015923749837104605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G033082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F01LogValue.hi) - (1 : Rat))) = N3.frac (15526020558662032150751374719334717) (11030132973967385398172671016960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003184749967420921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8617291385912019842322399232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (129232918810000000 : Int) * (1690787591721 : Int) * (8617291385912019842322399232 : Int) = (1707073559108089227906328125 : Int) * 1003184749967420921 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G033082Y * q11EdgeS001G033082F01AtanValue.hi) = N3.frac (1707073559108089227906328125) (8617291385912019842322399232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11030132973967385398172671016960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8617291385912019842322399232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11030132973967385398172671016960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((15526020558662032150751374719334717 : Int) * 8617291385912019842322399232 + (1707073559108089227906328125 : Int) * 11030132973967385398172671016960000) * (11030132973967385398172671016960000 : Int) = (17711074714320386362471474719334717 : Int) * 11030132973967385398172671016960000 * 8617291385912019842322399232 := rfl
  have hBridge77 : ((q11EdgeS001G033082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082F01AtanValue.hi)) = N3.frac (17711074714320386362471474719334717) (11030132973967385398172671016960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11030132973967385398172671016960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1765484843629 : Int) * 11030132973967385398172671016960000 ≤ (17711074714278694716340214471743059 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7035599840943806516276750171766784 rfl
  have hInt80 : (17711074714278694716340214471743059 : Int) * 1099511627776 < ((1765484843629 : Int)+1) * 11030132973967385398172671016960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3994533133023578881895920845193215 rfl
  have hBridge81 : (rdn ((q11EdgeS001G033082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082F01AtanValue.lo))) = N3.frac (1765484843629) 1099511627776 := root129_rdn_cert (1765484843629 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11030132973967385398172671016960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1765484843634 : Int)-1) * 11030132973967385398172671016960000 < (17711074714320386362471474719334717 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8755517647517192711370737442619391 rfl
  have hInt84 : (17711074714320386362471474719334717 : Int) * 1099511627776 ≤ (1765484843634 : Int) * 11030132973967385398172671016960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2274615326450192686801933574340608 rfl
  have hBridge85 : (rup ((q11EdgeS001G033082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082F01AtanValue.hi))) = N3.frac (1765484843634) 1099511627776 := root129_rup_cert (1765484843634 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G033082F01.g.lo = N3.frac (1765484843629) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1765484843629 : Int) * 1099511627776 = (1765484843629 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G033082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082F01AtanValue.lo))) = q11EdgeS001G033082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G033082F01.g.hi = N3.frac (882742421817) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1765484843634 : Int) * 549755813888 = (882742421817 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G033082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082F01AtanValue.hi))) = q11EdgeS001G033082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G033082F01.l.lo = N3.frac (2993051200423) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2993051200423 : Int) * 2199023255552 = (2993051200423 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F01LogValue.lo) = q11EdgeS001G033082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G033082F01.l.hi = N3.frac (2993051200425) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2993051200425 : Int) * 2199023255552 = (2993051200425 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F01LogValue.hi) = q11EdgeS001G033082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G033082F01.a.lo = N3.frac (1690787591719) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1690787591719 : Int) * 1099511627776 = (1690787591719 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G033082F01AtanValue.lo = q11EdgeS001G033082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G033082F01.a.hi = N3.frac (1690787591721) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1690787591721 : Int) * 1099511627776 = (1690787591721 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G033082F01AtanValue.hi = q11EdgeS001G033082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G033082F01_exact : edge (q11EdgeS001G033082X + frequencyEdge 1) q11EdgeS001G033082Y = q11EdgeS001G033082F01 := by
  rw [q11EdgeS001G033082F01U_exact]
  exact q11EdgeS001G033082F01AtU_exact

end Li2Lean.P0.Q11Data
end
