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
def q11EdgeS001G033082F00U : Rat := ((14537570127693019190829 : Rat) / 5015923749837104605000)
def q11EdgeS001G033082F00LogArgument : Rat := ((211758473900196227596949541129423281917707241 : Rat) / 25159491064179920738934272409712206025000000)
def q11EdgeS001G033082F00AtanArgument : Rat := ((14537570127693019190829 : Rat) / 646164594050000000000)
theorem q11EdgeS001G033082F00U_exact : q11EdgeS001G033082X + frequencyEdge 0 = q11EdgeS001G033082F00U := by
  have hBridge1 : q11EdgeS001G033082X = N3.frac (12029608252774466888329) (5015923749837104605000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029608252774466888329 : Int) * 2 + (1 : Int) * 5015923749837104605000) * (5015923749837104605000 : Int) = (14537570127693019190829 : Int) * 5015923749837104605000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G033082X + frequencyEdge 0) = N3.frac (14537570127693019190829) (5015923749837104605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G033082F00U = N3.frac (14537570127693019190829) (5015923749837104605000) := rfl
  have hInt9 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14537570127693019190829 : Int) * 5015923749837104605000 = (14537570127693019190829 : Int) * 5015923749837104605000 := rfl
  have hBridge12 : (q11EdgeS001G033082X + frequencyEdge 0) = q11EdgeS001G033082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G033082F00LogArgument_exact : q11EdgeS001G033082F00U ^ 2 + q11EdgeS001G033082Y ^ 2 = q11EdgeS001G033082F00LogArgument := by
  have hBridge1 : q11EdgeS001G033082F00U = N3.frac (14537570127693019190829) (5015923749837104605000) := rfl
  have hInt2 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14537570127693019190829 : Int) * (14537570127693019190829 : Int) * (25159491064179920738934272409712206025000000 : Int) = (211340945217592426301547041129423281917707241 : Int) * 5015923749837104605000 * 5015923749837104605000 := rfl
  have hBridge6 : (q11EdgeS001G033082F00U * q11EdgeS001G033082F00U) = N3.frac (211340945217592426301547041129423281917707241) (25159491064179920738934272409712206025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F00U ^ 2) = (q11EdgeS001G033082F00U * q11EdgeS001G033082F00U) := pow_two q11EdgeS001G033082F00U
  have hBridge8 : (q11EdgeS001G033082F00U ^ 2) = N3.frac (211340945217592426301547041129423281917707241) (25159491064179920738934272409712206025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((211340945217592426301547041129423281917707241 : Int) * 1006379642567196829557370896388488241 + (16701147304152051816100000000000000 : Int) * 25159491064179920738934272409712206025000000) * (25159491064179920738934272409712206025000000 : Int) = (211758473900196227596949541129423281917707241 : Int) * 25159491064179920738934272409712206025000000 * 1006379642567196829557370896388488241 := rfl
  have hBridge21 : ((q11EdgeS001G033082F00U ^ 2) + (q11EdgeS001G033082Y ^ 2)) = N3.frac (211758473900196227596949541129423281917707241) (25159491064179920738934272409712206025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G033082F00LogArgument = N3.frac (211758473900196227596949541129423281917707241) (25159491064179920738934272409712206025000000) := rfl
  have hInt23 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (211758473900196227596949541129423281917707241 : Int) * 25159491064179920738934272409712206025000000 = (211758473900196227596949541129423281917707241 : Int) * 25159491064179920738934272409712206025000000 := rfl
  have hBridge26 : ((q11EdgeS001G033082F00U ^ 2) + (q11EdgeS001G033082Y ^ 2)) = q11EdgeS001G033082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G033082F00AtanArgument_exact : q11EdgeS001G033082F00U / q11EdgeS001G033082Y = q11EdgeS001G033082F00AtanArgument := by
  have hBridge1 : q11EdgeS001G033082F00U = N3.frac (14537570127693019190829) (5015923749837104605000) := rfl
  have hBridge2 : q11EdgeS001G033082Y = N3.frac (129232918810000000) (1003184749967420921) := rfl
  have hInt3 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003184749967420921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (129232918810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14537570127693019190829 : Int) * 1003184749967420921 * (646164594050000000000 : Int) = (14537570127693019190829 : Int) * 5015923749837104605000 * (129232918810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G033082F00U / q11EdgeS001G033082Y) = N3.frac (14537570127693019190829) (646164594050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G033082F00AtanArgument = N3.frac (14537570127693019190829) (646164594050000000000) := rfl
  have hInt10 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14537570127693019190829 : Int) * 646164594050000000000 = (14537570127693019190829 : Int) * 646164594050000000000 := rfl
  have hBridge13 : (q11EdgeS001G033082F00U / q11EdgeS001G033082Y) = q11EdgeS001G033082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G033082F00LogK : Int := 3
def q11EdgeS001G033082F00LogDown : Rat := ((578387356235 : Rat) / 549755813888)
def q11EdgeS001G033082F00LogUp : Rat := ((1156774712471 : Rat) / 1099511627776)
def q11EdgeS001G033082F00LogY : Rat := ((28631542347 : Rat) / 1128143170123)
theorem q11EdgeS001G033082F00LogK_exact : logRed q11EdgeS001G033082F00LogArgument = q11EdgeS001G033082F00LogK := by
  have hBridge1 : q11EdgeS001G033082F00LogArgument = N3.frac (211758473900196227596949541129423281917707241) (25159491064179920738934272409712206025000000) := rfl
  have hInt2 : (25159491064179920738934272409712206025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (11121653933836278800416496602826684905646361 : Int) * 211758473900196227596949541129423281917707241 + (-93606999373222397316137179906251558043614491 : Int) * 25159491064179920738934272409712206025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G033082F00LogArgument.num = (211758473900196227596949541129423281917707241 : Int) ∧ q11EdgeS001G033082F00LogArgument.den = (25159491064179920738934272409712206025000000 : Nat) := N3.canonical hInt2 (11121653933836278800416496602826684905646361) (-93606999373222397316137179906251558043614491) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 211758473900196227596949541129423281917707241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (211758473900196227596949541129423281917707241 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 211758473900196227596949541129423281917707241 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25159491064179920738934272409712206025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25159491064179920738934272409712206025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25159491064179920738934272409712206025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (201275928513439365911474179277697648200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (211758473900196227596949541129423281917707241 : Int) * 1 * (201275928513439365911474179277697648200000000 : Int) = (211758473900196227596949541129423281917707241 : Int) * 25159491064179920738934272409712206025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS001G033082F00LogArgument / pow2z (3 : Int)) = N3.frac (211758473900196227596949541129423281917707241) (201275928513439365911474179277697648200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (201275928513439365911474179277697648200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201275928513439365911474179277697648199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (211758473900196227596949541129423281917707241 : Int) * 3 ≤ (4 : Int) * 201275928513439365911474179277697648200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 169828292353168780855048093722520747046878277 rfl
  have hBridge42 : (q11EdgeS001G033082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (201275928513439365911474179277697648200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201275928513439365911474179277697648199999999 rfl
  have hInt45 : (2 : Int) * 201275928513439365911474179277697648200000000 ≤ (211758473900196227596949541129423281917707241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 232723564673709950967900264832874549353121723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G033082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS001G033082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G033082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 211758473900196227596949541129423281917707241 : Int) - (Nat.log2 25159491064179920738934272409712206025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G033082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS001G033082F00LogDown_exact : rdn (q11EdgeS001G033082F00LogArgument / pow2z q11EdgeS001G033082F00LogK) = q11EdgeS001G033082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G033082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G033082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G033082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082F00LogArgument = N3.frac (211758473900196227596949541129423281917707241) (25159491064179920738934272409712206025000000) := rfl
  have hInt10 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (201275928513439365911474179277697648200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211758473900196227596949541129423281917707241 : Int) * 1 * (201275928513439365911474179277697648200000000 : Int) = (211758473900196227596949541129423281917707241 : Int) * 25159491064179920738934272409712206025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082F00LogArgument / pow2z q11EdgeS001G033082F00LogK) = N3.frac (211758473900196227596949541129423281917707241) (201275928513439365911474179277697648200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (201275928513439365911474179277697648200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1156774712470 : Int) * 201275928513439365911474179277697648200000000 ≤ (211758473900196227596949541129423281917707241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 100268537911899611560524909300222375731926016 rfl
  have hInt18 : (211758473900196227596949541129423281917707241 : Int) * 1099511627776 < ((1156774712470 : Int)+1) * 201275928513439365911474179277697648200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101007390601539754350949269977475272468073983 rfl
  have hBridge19 : (rdn (q11EdgeS001G033082F00LogArgument / pow2z q11EdgeS001G033082F00LogK)) = N3.frac (1156774712470) 1099511627776 := root129_rdn_cert (1156774712470 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G033082F00LogDown = N3.frac (578387356235) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1156774712470 : Int) * 549755813888 = (578387356235 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G033082F00LogArgument / pow2z q11EdgeS001G033082F00LogK)) = q11EdgeS001G033082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G033082F00LogUp_exact : rup (q11EdgeS001G033082F00LogArgument / pow2z q11EdgeS001G033082F00LogK) = q11EdgeS001G033082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G033082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G033082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G033082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082F00LogArgument = N3.frac (211758473900196227596949541129423281917707241) (25159491064179920738934272409712206025000000) := rfl
  have hInt10 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (201275928513439365911474179277697648200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211758473900196227596949541129423281917707241 : Int) * 1 * (201275928513439365911474179277697648200000000 : Int) = (211758473900196227596949541129423281917707241 : Int) * 25159491064179920738934272409712206025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082F00LogArgument / pow2z q11EdgeS001G033082F00LogK) = N3.frac (211758473900196227596949541129423281917707241) (201275928513439365911474179277697648200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (201275928513439365911474179277697648200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1156774712471 : Int)-1) * 201275928513439365911474179277697648200000000 < (211758473900196227596949541129423281917707241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100268537911899611560524909300222375731926015 rfl
  have hInt18 : (211758473900196227596949541129423281917707241 : Int) * 1099511627776 ≤ (1156774712471 : Int) * 201275928513439365911474179277697648200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101007390601539754350949269977475272468073984 rfl
  have hBridge19 : (rup (q11EdgeS001G033082F00LogArgument / pow2z q11EdgeS001G033082F00LogK)) = N3.frac (1156774712471) 1099511627776 := root129_rup_cert (1156774712471 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G033082F00LogUp = N3.frac (1156774712471) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1156774712471 : Int) * 1099511627776 = (1156774712471 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G033082F00LogArgument / pow2z q11EdgeS001G033082F00LogK)) = q11EdgeS001G033082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G033082F00LogY_exact : logCoordinate q11EdgeS001G033082F00LogDown = q11EdgeS001G033082F00LogY := by
  have hBridge1 : q11EdgeS001G033082F00LogDown = N3.frac (578387356235) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((578387356235 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (28631542347 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G033082F00LogDown - (1 : Rat)) = N3.frac (28631542347) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((578387356235 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1128143170123 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G033082F00LogDown + (1 : Rat)) = N3.frac (1128143170123) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1128143170123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1128143170123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28631542347 : Int) * 549755813888 * (1128143170123 : Int) = (28631542347 : Int) * 549755813888 * (1128143170123 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G033082F00LogDown - (1 : Rat)) / (q11EdgeS001G033082F00LogDown + (1 : Rat))) = N3.frac (28631542347) (1128143170123) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G033082F00LogDown = ((q11EdgeS001G033082F00LogDown - (1 : Rat)) / (q11EdgeS001G033082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G033082F00LogDown = N3.frac (28631542347) (1128143170123) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G033082F00LogY = N3.frac (28631542347) (1128143170123) := rfl
  have hInt23 : (1128143170123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1128143170123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28631542347 : Int) * 1128143170123 = (28631542347 : Int) * 1128143170123 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G033082F00LogDown = q11EdgeS001G033082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G033082F00LogH0 : Rat := ((1285867397306354660447614417354900794416343312474259668293455186427286872133320429701610613732205123550401684364986436881708 : Rat) / 1285591269212408494914341961373744840771524566969671562497426281144261546296370007534505659629516715931067381410380547259865)
def q11EdgeS001G033082F00LogH1 : Rat := ((1010514064868740823787412458259052175960253325229286324370845553517363245415882733687382362194631681 : Rat) / 3030370517627622369985813699771523888162486661701901199277153976121142628557331016973249729671227555)
def q11EdgeS001G033082F00LogH2 : Rat := ((158809288597662275283871524596432128539894467661576043151699723876358570848 : Rat) / 793681103441269945287895230479850247223878300611432620850754115595942900265)
def q11EdgeS001G033082F00LogH3 : Rat := ((17826545424970645233954165570949040501309304847751 : Rat) / 124723301714188361600513982867833601122228968391357)
def q11EdgeS001G033082F00LogH4 : Rat := ((14007155022201405806602100 : Rat) / 125997994217222039863677771)
def q11EdgeS001G033082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G033082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G033082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G033082F00LogP1 : Rat := ((819765217168054268409 : Rat) / 1272707012295172119835129)
def q11EdgeS001G033082F00LogP2 : Rat := ((672015011278587176648402496636484215391281 : Rat) / 1619783139145303397409272504777059754834142446641)
def q11EdgeS001G033082F00LogP3 : Rat := ((550894531660983455398883857017325383138121646908435106132341929 : Rat) / 2061509359587714143604922676571039603178904676912812002209750949599851689)
def q11EdgeS001G033082F00LogP4 : Rat := ((451604175383759650237281108812117023334037210951473341878640590517006585411930820961 : Rat) / 2623697417859413307347024848287033669404750356451862510196670109195794483599420793916233532182881)
def q11EdgeS001G033082F00LogP5 : Rat := ((370209394907467797257176304495885723861517727112605726089691646620263331783427788618119519553719617321049 : Rat) / 3339198101850411675102186912659077508497466407713432629863444886088991029341220798790923791245497963457317873793196226649)
def q11EdgeS001G033082F00LogP6 : Rat := ((303484785013974302758354208981109336705725450389826772541652093414414860765751589798155672325389478190269612616233334171441041 : Rat) / 4249820839667747296261844107038324014876277168281837000906879386728847125459499420238702137644463469426760898632474427136382279413827770796152721)
theorem q11EdgeS001G033082F00LogH6_exact : hsum (q11EdgeS001G033082F00LogY ^ 2) 6 0 = q11EdgeS001G033082F00LogH6 := by
  have hBridge1 : q11EdgeS001G033082F00LogY = N3.frac (28631542347) (1128143170123) := rfl
  have hInt2 : (1128143170123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1128143170123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1272707012295172119835129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28631542347 : Int) * (28631542347 : Int) * (1272707012295172119835129 : Int) = (819765217168054268409 : Int) * 1128143170123 * 1128143170123 := rfl
  have hBridge6 : (q11EdgeS001G033082F00LogY * q11EdgeS001G033082F00LogY) = N3.frac (819765217168054268409) (1272707012295172119835129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F00LogY ^ 2) = (q11EdgeS001G033082F00LogY * q11EdgeS001G033082F00LogY) := pow_two q11EdgeS001G033082F00LogY
  have hBridge8 : (q11EdgeS001G033082F00LogY ^ 2) = N3.frac (819765217168054268409) (1272707012295172119835129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G033082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G033082F00LogH5_exact : hsum (q11EdgeS001G033082F00LogY ^ 2) 5 1 = q11EdgeS001G033082F00LogH5 := by
  have hBridge1 : q11EdgeS001G033082F00LogY = N3.frac (28631542347) (1128143170123) := rfl
  have hInt2 : (1128143170123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1128143170123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1272707012295172119835129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28631542347 : Int) * (28631542347 : Int) * (1272707012295172119835129 : Int) = (819765217168054268409 : Int) * 1128143170123 * 1128143170123 := rfl
  have hBridge6 : (q11EdgeS001G033082F00LogY * q11EdgeS001G033082F00LogY) = N3.frac (819765217168054268409) (1272707012295172119835129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F00LogY ^ 2) = (q11EdgeS001G033082F00LogY * q11EdgeS001G033082F00LogY) := pow_two q11EdgeS001G033082F00LogY
  have hBridge8 : (q11EdgeS001G033082F00LogY ^ 2) = N3.frac (819765217168054268409) (1272707012295172119835129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1272707012295172119835129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (819765217168054268409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1272707012295172119835129 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G033082F00LogY ^ 2) * q11EdgeS001G033082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G033082F00LogY ^ 2) * q11EdgeS001G033082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G033082F00LogY ^ 2) * q11EdgeS001G033082F00LogH6)) = q11EdgeS001G033082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082F00LogY ^ 2) 5 0 q11EdgeS001G033082F00LogH6 q11EdgeS001G033082F00LogH5 q11EdgeS001G033082F00LogH6_exact hBridge32
theorem q11EdgeS001G033082F00LogH4_exact : hsum (q11EdgeS001G033082F00LogY ^ 2) 4 2 = q11EdgeS001G033082F00LogH4 := by
  have hBridge1 : q11EdgeS001G033082F00LogY = N3.frac (28631542347) (1128143170123) := rfl
  have hInt2 : (1128143170123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1128143170123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1272707012295172119835129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28631542347 : Int) * (28631542347 : Int) * (1272707012295172119835129 : Int) = (819765217168054268409 : Int) * 1128143170123 * 1128143170123 := rfl
  have hBridge6 : (q11EdgeS001G033082F00LogY * q11EdgeS001G033082F00LogY) = N3.frac (819765217168054268409) (1272707012295172119835129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F00LogY ^ 2) = (q11EdgeS001G033082F00LogY * q11EdgeS001G033082F00LogY) := pow_two q11EdgeS001G033082F00LogY
  have hBridge8 : (q11EdgeS001G033082F00LogY ^ 2) = N3.frac (819765217168054268409) (1272707012295172119835129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082F00LogH4 = N3.frac (14007155022201405806602100) (125997994217222039863677771) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1272707012295172119835129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13999777135246893318186419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (819765217168054268409 : Int) * (1 : Int) * (13999777135246893318186419 : Int) = (819765217168054268409 : Int) * 1272707012295172119835129 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G033082F00LogY ^ 2) * q11EdgeS001G033082F00LogH5) = N3.frac (819765217168054268409) (13999777135246893318186419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13999777135246893318186419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (125997994217222039863677771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13999777135246893318186419 + (819765217168054268409 : Int) * 9) * (125997994217222039863677771 : Int) = (14007155022201405806602100 : Int) * 9 * 13999777135246893318186419 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G033082F00LogY ^ 2) * q11EdgeS001G033082F00LogH5)) = N3.frac (14007155022201405806602100) (125997994217222039863677771) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (125997994217222039863677771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (125997994217222039863677771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14007155022201405806602100 : Int) * 125997994217222039863677771 = (14007155022201405806602100 : Int) * 125997994217222039863677771 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G033082F00LogY ^ 2) * q11EdgeS001G033082F00LogH5)) = q11EdgeS001G033082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082F00LogY ^ 2) 4 1 q11EdgeS001G033082F00LogH5 q11EdgeS001G033082F00LogH4 q11EdgeS001G033082F00LogH5_exact hBridge32
theorem q11EdgeS001G033082F00LogH3_exact : hsum (q11EdgeS001G033082F00LogY ^ 2) 3 3 = q11EdgeS001G033082F00LogH3 := by
  have hBridge1 : q11EdgeS001G033082F00LogY = N3.frac (28631542347) (1128143170123) := rfl
  have hInt2 : (1128143170123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1128143170123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1272707012295172119835129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28631542347 : Int) * (28631542347 : Int) * (1272707012295172119835129 : Int) = (819765217168054268409 : Int) * 1128143170123 * 1128143170123 := rfl
  have hBridge6 : (q11EdgeS001G033082F00LogY * q11EdgeS001G033082F00LogY) = N3.frac (819765217168054268409) (1272707012295172119835129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F00LogY ^ 2) = (q11EdgeS001G033082F00LogY * q11EdgeS001G033082F00LogY) := pow_two q11EdgeS001G033082F00LogY
  have hBridge8 : (q11EdgeS001G033082F00LogY ^ 2) = N3.frac (819765217168054268409) (1272707012295172119835129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082F00LogH3 = N3.frac (17826545424970645233954165570949040501309304847751) (124723301714188361600513982867833601122228968391357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082F00LogH4 = N3.frac (14007155022201405806602100) (125997994217222039863677771) := rfl
  have hInt19 : (1272707012295172119835129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (125997994217222039863677771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17817614530598337371501997552547657303175566913051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (819765217168054268409 : Int) * (14007155022201405806602100 : Int) * (17817614530598337371501997552547657303175566913051 : Int) = (1275842053186837493166859771626171161962562100 : Int) * 1272707012295172119835129 * 125997994217222039863677771 := rfl
  have hBridge23 : ((q11EdgeS001G033082F00LogY ^ 2) * q11EdgeS001G033082F00LogH4) = N3.frac (1275842053186837493166859771626171161962562100) (17817614530598337371501997552547657303175566913051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17817614530598337371501997552547657303175566913051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (124723301714188361600513982867833601122228968391357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17817614530598337371501997552547657303175566913051 + (1275842053186837493166859771626171161962562100 : Int) * 7) * (124723301714188361600513982867833601122228968391357 : Int) = (17826545424970645233954165570949040501309304847751 : Int) * 7 * 17817614530598337371501997552547657303175566913051 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G033082F00LogY ^ 2) * q11EdgeS001G033082F00LogH4)) = N3.frac (17826545424970645233954165570949040501309304847751) (124723301714188361600513982867833601122228968391357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (124723301714188361600513982867833601122228968391357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (124723301714188361600513982867833601122228968391357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17826545424970645233954165570949040501309304847751 : Int) * 124723301714188361600513982867833601122228968391357 = (17826545424970645233954165570949040501309304847751 : Int) * 124723301714188361600513982867833601122228968391357 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G033082F00LogY ^ 2) * q11EdgeS001G033082F00LogH4)) = q11EdgeS001G033082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082F00LogY ^ 2) 3 2 q11EdgeS001G033082F00LogH4 q11EdgeS001G033082F00LogH3 q11EdgeS001G033082F00LogH4_exact hBridge32
theorem q11EdgeS001G033082F00LogH2_exact : hsum (q11EdgeS001G033082F00LogY ^ 2) 2 4 = q11EdgeS001G033082F00LogH2 := by
  have hBridge1 : q11EdgeS001G033082F00LogY = N3.frac (28631542347) (1128143170123) := rfl
  have hInt2 : (1128143170123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1128143170123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1272707012295172119835129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28631542347 : Int) * (28631542347 : Int) * (1272707012295172119835129 : Int) = (819765217168054268409 : Int) * 1128143170123 * 1128143170123 := rfl
  have hBridge6 : (q11EdgeS001G033082F00LogY * q11EdgeS001G033082F00LogY) = N3.frac (819765217168054268409) (1272707012295172119835129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F00LogY ^ 2) = (q11EdgeS001G033082F00LogY * q11EdgeS001G033082F00LogY) := pow_two q11EdgeS001G033082F00LogY
  have hBridge8 : (q11EdgeS001G033082F00LogY ^ 2) = N3.frac (819765217168054268409) (1272707012295172119835129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082F00LogH2 = N3.frac (158809288597662275283871524596432128539894467661576043151699723876358570848) (793681103441269945287895230479850247223878300611432620850754115595942900265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082F00LogH3 = N3.frac (17826545424970645233954165570949040501309304847751) (124723301714188361600513982867833601122228968391357) := rfl
  have hInt19 : (1272707012295172119835129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (124723301714188361600513982867833601122228968391357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (158736220688253989057579046095970049444775660122286524170150823119188580053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (819765217168054268409 : Int) * (17826545424970645233954165570949040501309304847751 : Int) * (158736220688253989057579046095970049444775660122286524170150823119188580053 : Int) = (14613581881657245258495700092415819023761507857903796309780151433998159 : Int) * 1272707012295172119835129 * 124723301714188361600513982867833601122228968391357 := rfl
  have hBridge23 : ((q11EdgeS001G033082F00LogY ^ 2) * q11EdgeS001G033082F00LogH3) = N3.frac (14613581881657245258495700092415819023761507857903796309780151433998159) (158736220688253989057579046095970049444775660122286524170150823119188580053) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (158736220688253989057579046095970049444775660122286524170150823119188580053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (793681103441269945287895230479850247223878300611432620850754115595942900265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 158736220688253989057579046095970049444775660122286524170150823119188580053 + (14613581881657245258495700092415819023761507857903796309780151433998159 : Int) * 5) * (793681103441269945287895230479850247223878300611432620850754115595942900265 : Int) = (158809288597662275283871524596432128539894467661576043151699723876358570848 : Int) * 5 * 158736220688253989057579046095970049444775660122286524170150823119188580053 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G033082F00LogY ^ 2) * q11EdgeS001G033082F00LogH3)) = N3.frac (158809288597662275283871524596432128539894467661576043151699723876358570848) (793681103441269945287895230479850247223878300611432620850754115595942900265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (793681103441269945287895230479850247223878300611432620850754115595942900265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (793681103441269945287895230479850247223878300611432620850754115595942900265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (158809288597662275283871524596432128539894467661576043151699723876358570848 : Int) * 793681103441269945287895230479850247223878300611432620850754115595942900265 = (158809288597662275283871524596432128539894467661576043151699723876358570848 : Int) * 793681103441269945287895230479850247223878300611432620850754115595942900265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G033082F00LogY ^ 2) * q11EdgeS001G033082F00LogH3)) = q11EdgeS001G033082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082F00LogY ^ 2) 2 3 q11EdgeS001G033082F00LogH3 q11EdgeS001G033082F00LogH2 q11EdgeS001G033082F00LogH3_exact hBridge32
theorem q11EdgeS001G033082F00LogH1_exact : hsum (q11EdgeS001G033082F00LogY ^ 2) 1 5 = q11EdgeS001G033082F00LogH1 := by
  have hBridge1 : q11EdgeS001G033082F00LogY = N3.frac (28631542347) (1128143170123) := rfl
  have hInt2 : (1128143170123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1128143170123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1272707012295172119835129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28631542347 : Int) * (28631542347 : Int) * (1272707012295172119835129 : Int) = (819765217168054268409 : Int) * 1128143170123 * 1128143170123 := rfl
  have hBridge6 : (q11EdgeS001G033082F00LogY * q11EdgeS001G033082F00LogY) = N3.frac (819765217168054268409) (1272707012295172119835129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F00LogY ^ 2) = (q11EdgeS001G033082F00LogY * q11EdgeS001G033082F00LogY) := pow_two q11EdgeS001G033082F00LogY
  have hBridge8 : (q11EdgeS001G033082F00LogY ^ 2) = N3.frac (819765217168054268409) (1272707012295172119835129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082F00LogH1 = N3.frac (1010514064868740823787412458259052175960253325229286324370845553517363245415882733687382362194631681) (3030370517627622369985813699771523888162486661701901199277153976121142628557331016973249729671227555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082F00LogH2 = N3.frac (158809288597662275283871524596432128539894467661576043151699723876358570848) (793681103441269945287895230479850247223878300611432620850754115595942900265) := rfl
  have hInt19 : (1272707012295172119835129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (793681103441269945287895230479850247223878300611432620850754115595942900265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1010123505875874123328604566590507962720828887233967066425717992040380876185777005657749909890409185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (819765217168054268409 : Int) * (158809288597662275283871524596432128539894467661576043151699723876358570848 : Int) * (1010123505875874123328604566590507962720828887233967066425717992040380876185777005657749909890409185 : Int) = (130186330955566819602630556181404413141479331773085981709187158994123076701909343210817434740832 : Int) * 1272707012295172119835129 * 793681103441269945287895230479850247223878300611432620850754115595942900265 := rfl
  have hBridge23 : ((q11EdgeS001G033082F00LogY ^ 2) * q11EdgeS001G033082F00LogH2) = N3.frac (130186330955566819602630556181404413141479331773085981709187158994123076701909343210817434740832) (1010123505875874123328604566590507962720828887233967066425717992040380876185777005657749909890409185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1010123505875874123328604566590507962720828887233967066425717992040380876185777005657749909890409185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3030370517627622369985813699771523888162486661701901199277153976121142628557331016973249729671227555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1010123505875874123328604566590507962720828887233967066425717992040380876185777005657749909890409185 + (130186330955566819602630556181404413141479331773085981709187158994123076701909343210817434740832 : Int) * 3) * (3030370517627622369985813699771523888162486661701901199277153976121142628557331016973249729671227555 : Int) = (1010514064868740823787412458259052175960253325229286324370845553517363245415882733687382362194631681 : Int) * 3 * 1010123505875874123328604566590507962720828887233967066425717992040380876185777005657749909890409185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G033082F00LogY ^ 2) * q11EdgeS001G033082F00LogH2)) = N3.frac (1010514064868740823787412458259052175960253325229286324370845553517363245415882733687382362194631681) (3030370517627622369985813699771523888162486661701901199277153976121142628557331016973249729671227555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3030370517627622369985813699771523888162486661701901199277153976121142628557331016973249729671227555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3030370517627622369985813699771523888162486661701901199277153976121142628557331016973249729671227555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1010514064868740823787412458259052175960253325229286324370845553517363245415882733687382362194631681 : Int) * 3030370517627622369985813699771523888162486661701901199277153976121142628557331016973249729671227555 = (1010514064868740823787412458259052175960253325229286324370845553517363245415882733687382362194631681 : Int) * 3030370517627622369985813699771523888162486661701901199277153976121142628557331016973249729671227555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G033082F00LogY ^ 2) * q11EdgeS001G033082F00LogH2)) = q11EdgeS001G033082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082F00LogY ^ 2) 1 4 q11EdgeS001G033082F00LogH2 q11EdgeS001G033082F00LogH1 q11EdgeS001G033082F00LogH2_exact hBridge32
theorem q11EdgeS001G033082F00LogH0_exact : hsum (q11EdgeS001G033082F00LogY ^ 2) 0 6 = q11EdgeS001G033082F00LogH0 := by
  have hBridge1 : q11EdgeS001G033082F00LogY = N3.frac (28631542347) (1128143170123) := rfl
  have hInt2 : (1128143170123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1128143170123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1272707012295172119835129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28631542347 : Int) * (28631542347 : Int) * (1272707012295172119835129 : Int) = (819765217168054268409 : Int) * 1128143170123 * 1128143170123 := rfl
  have hBridge6 : (q11EdgeS001G033082F00LogY * q11EdgeS001G033082F00LogY) = N3.frac (819765217168054268409) (1272707012295172119835129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F00LogY ^ 2) = (q11EdgeS001G033082F00LogY * q11EdgeS001G033082F00LogY) := pow_two q11EdgeS001G033082F00LogY
  have hBridge8 : (q11EdgeS001G033082F00LogY ^ 2) = N3.frac (819765217168054268409) (1272707012295172119835129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082F00LogH0 = N3.frac (1285867397306354660447614417354900794416343312474259668293455186427286872133320429701610613732205123550401684364986436881708) (1285591269212408494914341961373744840771524566969671562497426281144261546296370007534505659629516715931067381410380547259865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082F00LogH1 = N3.frac (1010514064868740823787412458259052175960253325229286324370845553517363245415882733687382362194631681) (3030370517627622369985813699771523888162486661701901199277153976121142628557331016973249729671227555) := rfl
  have hInt19 : (1272707012295172119835129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3030370517627622369985813699771523888162486661701901199277153976121142628557331016973249729671227555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1285591269212408494914341961373744840771524566969671562497426281144261546296370007534505659629516715931067381410380547259865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (819765217168054268409 : Int) * (1010514064868740823787412458259052175960253325229286324370845553517363245415882733687382362194631681 : Int) * (1285591269212408494914341961373744840771524566969671562497426281144261546296370007534505659629516715931067381410380547259865 : Int) = (276128093946165533272455981155953644818745504588105796028905283025325836950422167104954102688407619334302954605889621843 : Int) * 1272707012295172119835129 * 3030370517627622369985813699771523888162486661701901199277153976121142628557331016973249729671227555 := rfl
  have hBridge23 : ((q11EdgeS001G033082F00LogY ^ 2) * q11EdgeS001G033082F00LogH1) = N3.frac (276128093946165533272455981155953644818745504588105796028905283025325836950422167104954102688407619334302954605889621843) (1285591269212408494914341961373744840771524566969671562497426281144261546296370007534505659629516715931067381410380547259865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1285591269212408494914341961373744840771524566969671562497426281144261546296370007534505659629516715931067381410380547259865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1285591269212408494914341961373744840771524566969671562497426281144261546296370007534505659629516715931067381410380547259865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1285591269212408494914341961373744840771524566969671562497426281144261546296370007534505659629516715931067381410380547259865 + (276128093946165533272455981155953644818745504588105796028905283025325836950422167104954102688407619334302954605889621843 : Int) * 1) * (1285591269212408494914341961373744840771524566969671562497426281144261546296370007534505659629516715931067381410380547259865 : Int) = (1285867397306354660447614417354900794416343312474259668293455186427286872133320429701610613732205123550401684364986436881708 : Int) * 1 * 1285591269212408494914341961373744840771524566969671562497426281144261546296370007534505659629516715931067381410380547259865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G033082F00LogY ^ 2) * q11EdgeS001G033082F00LogH1)) = N3.frac (1285867397306354660447614417354900794416343312474259668293455186427286872133320429701610613732205123550401684364986436881708) (1285591269212408494914341961373744840771524566969671562497426281144261546296370007534505659629516715931067381410380547259865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1285591269212408494914341961373744840771524566969671562497426281144261546296370007534505659629516715931067381410380547259865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1285591269212408494914341961373744840771524566969671562497426281144261546296370007534505659629516715931067381410380547259865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1285867397306354660447614417354900794416343312474259668293455186427286872133320429701610613732205123550401684364986436881708 : Int) * 1285591269212408494914341961373744840771524566969671562497426281144261546296370007534505659629516715931067381410380547259865 = (1285867397306354660447614417354900794416343312474259668293455186427286872133320429701610613732205123550401684364986436881708 : Int) * 1285591269212408494914341961373744840771524566969671562497426281144261546296370007534505659629516715931067381410380547259865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G033082F00LogY ^ 2) * q11EdgeS001G033082F00LogH1)) = q11EdgeS001G033082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082F00LogY ^ 2) 0 5 q11EdgeS001G033082F00LogH1 q11EdgeS001G033082F00LogH0 q11EdgeS001G033082F00LogH1_exact hBridge32
theorem q11EdgeS001G033082F00LogP0_exact : (q11EdgeS001G033082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G033082F00LogP0 := by
  have hBridge1 : q11EdgeS001G033082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G033082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G033082F00LogP1_exact : (q11EdgeS001G033082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G033082F00LogP1 := by
  have hBridge1 : q11EdgeS001G033082F00LogP1 = N3.frac (819765217168054268409) (1272707012295172119835129) := rfl
  have hBridge2 : q11EdgeS001G033082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G033082F00LogY = N3.frac (28631542347) (1128143170123) := rfl
  have hInt4 : (1128143170123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1128143170123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1272707012295172119835129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28631542347 : Int) * (28631542347 : Int) * (1272707012295172119835129 : Int) = (819765217168054268409 : Int) * 1128143170123 * 1128143170123 := rfl
  have hBridge8 : (q11EdgeS001G033082F00LogY * q11EdgeS001G033082F00LogY) = N3.frac (819765217168054268409) (1272707012295172119835129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082F00LogY ^ 2) = (q11EdgeS001G033082F00LogY * q11EdgeS001G033082F00LogY) := pow_two q11EdgeS001G033082F00LogY
  have hBridge10 : (q11EdgeS001G033082F00LogY ^ 2) = N3.frac (819765217168054268409) (1272707012295172119835129) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1272707012295172119835129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1272707012295172119835129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (819765217168054268409 : Int) * (1272707012295172119835129 : Int) = (819765217168054268409 : Int) * 1 * 1272707012295172119835129 := rfl
  have hBridge15 : (q11EdgeS001G033082F00LogP0 * (q11EdgeS001G033082F00LogY ^ 2)) = N3.frac (819765217168054268409) (1272707012295172119835129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1272707012295172119835129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1272707012295172119835129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (819765217168054268409 : Int) * 1272707012295172119835129 = (819765217168054268409 : Int) * 1272707012295172119835129 := rfl
  have hBridge19 : (q11EdgeS001G033082F00LogP0 * (q11EdgeS001G033082F00LogY ^ 2)) = q11EdgeS001G033082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082F00LogY ^ 2) 0 q11EdgeS001G033082F00LogP0 q11EdgeS001G033082F00LogP1 q11EdgeS001G033082F00LogP0_exact hBridge19
theorem q11EdgeS001G033082F00LogP2_exact : (q11EdgeS001G033082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G033082F00LogP2 := by
  have hBridge1 : q11EdgeS001G033082F00LogP2 = N3.frac (672015011278587176648402496636484215391281) (1619783139145303397409272504777059754834142446641) := rfl
  have hBridge2 : q11EdgeS001G033082F00LogP1 = N3.frac (819765217168054268409) (1272707012295172119835129) := rfl
  have hBridge3 : q11EdgeS001G033082F00LogY = N3.frac (28631542347) (1128143170123) := rfl
  have hInt4 : (1128143170123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1128143170123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1272707012295172119835129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28631542347 : Int) * (28631542347 : Int) * (1272707012295172119835129 : Int) = (819765217168054268409 : Int) * 1128143170123 * 1128143170123 := rfl
  have hBridge8 : (q11EdgeS001G033082F00LogY * q11EdgeS001G033082F00LogY) = N3.frac (819765217168054268409) (1272707012295172119835129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082F00LogY ^ 2) = (q11EdgeS001G033082F00LogY * q11EdgeS001G033082F00LogY) := pow_two q11EdgeS001G033082F00LogY
  have hBridge10 : (q11EdgeS001G033082F00LogY ^ 2) = N3.frac (819765217168054268409) (1272707012295172119835129) := hBridge9.trans hBridge8
  have hInt11 : (1272707012295172119835129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1272707012295172119835129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1619783139145303397409272504777059754834142446641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (819765217168054268409 : Int) * (819765217168054268409 : Int) * (1619783139145303397409272504777059754834142446641 : Int) = (672015011278587176648402496636484215391281 : Int) * 1272707012295172119835129 * 1272707012295172119835129 := rfl
  have hBridge15 : (q11EdgeS001G033082F00LogP1 * (q11EdgeS001G033082F00LogY ^ 2)) = N3.frac (672015011278587176648402496636484215391281) (1619783139145303397409272504777059754834142446641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1619783139145303397409272504777059754834142446641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1619783139145303397409272504777059754834142446641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (672015011278587176648402496636484215391281 : Int) * 1619783139145303397409272504777059754834142446641 = (672015011278587176648402496636484215391281 : Int) * 1619783139145303397409272504777059754834142446641 := rfl
  have hBridge19 : (q11EdgeS001G033082F00LogP1 * (q11EdgeS001G033082F00LogY ^ 2)) = q11EdgeS001G033082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082F00LogY ^ 2) 1 q11EdgeS001G033082F00LogP1 q11EdgeS001G033082F00LogP2 q11EdgeS001G033082F00LogP1_exact hBridge19
theorem q11EdgeS001G033082F00LogP3_exact : (q11EdgeS001G033082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G033082F00LogP3 := by
  have hBridge1 : q11EdgeS001G033082F00LogP3 = N3.frac (550894531660983455398883857017325383138121646908435106132341929) (2061509359587714143604922676571039603178904676912812002209750949599851689) := rfl
  have hBridge2 : q11EdgeS001G033082F00LogP2 = N3.frac (672015011278587176648402496636484215391281) (1619783139145303397409272504777059754834142446641) := rfl
  have hBridge3 : q11EdgeS001G033082F00LogY = N3.frac (28631542347) (1128143170123) := rfl
  have hInt4 : (1128143170123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1128143170123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1272707012295172119835129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28631542347 : Int) * (28631542347 : Int) * (1272707012295172119835129 : Int) = (819765217168054268409 : Int) * 1128143170123 * 1128143170123 := rfl
  have hBridge8 : (q11EdgeS001G033082F00LogY * q11EdgeS001G033082F00LogY) = N3.frac (819765217168054268409) (1272707012295172119835129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082F00LogY ^ 2) = (q11EdgeS001G033082F00LogY * q11EdgeS001G033082F00LogY) := pow_two q11EdgeS001G033082F00LogY
  have hBridge10 : (q11EdgeS001G033082F00LogY ^ 2) = N3.frac (819765217168054268409) (1272707012295172119835129) := hBridge9.trans hBridge8
  have hInt11 : (1619783139145303397409272504777059754834142446641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1272707012295172119835129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2061509359587714143604922676571039603178904676912812002209750949599851689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (672015011278587176648402496636484215391281 : Int) * (819765217168054268409 : Int) * (2061509359587714143604922676571039603178904676912812002209750949599851689 : Int) = (550894531660983455398883857017325383138121646908435106132341929 : Int) * 1619783139145303397409272504777059754834142446641 * 1272707012295172119835129 := rfl
  have hBridge15 : (q11EdgeS001G033082F00LogP2 * (q11EdgeS001G033082F00LogY ^ 2)) = N3.frac (550894531660983455398883857017325383138121646908435106132341929) (2061509359587714143604922676571039603178904676912812002209750949599851689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2061509359587714143604922676571039603178904676912812002209750949599851689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2061509359587714143604922676571039603178904676912812002209750949599851689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (550894531660983455398883857017325383138121646908435106132341929 : Int) * 2061509359587714143604922676571039603178904676912812002209750949599851689 = (550894531660983455398883857017325383138121646908435106132341929 : Int) * 2061509359587714143604922676571039603178904676912812002209750949599851689 := rfl
  have hBridge19 : (q11EdgeS001G033082F00LogP2 * (q11EdgeS001G033082F00LogY ^ 2)) = q11EdgeS001G033082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082F00LogY ^ 2) 2 q11EdgeS001G033082F00LogP2 q11EdgeS001G033082F00LogP3 q11EdgeS001G033082F00LogP2_exact hBridge19
theorem q11EdgeS001G033082F00LogP4_exact : (q11EdgeS001G033082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G033082F00LogP4 := by
  have hBridge1 : q11EdgeS001G033082F00LogP4 = N3.frac (451604175383759650237281108812117023334037210951473341878640590517006585411930820961) (2623697417859413307347024848287033669404750356451862510196670109195794483599420793916233532182881) := rfl
  have hBridge2 : q11EdgeS001G033082F00LogP3 = N3.frac (550894531660983455398883857017325383138121646908435106132341929) (2061509359587714143604922676571039603178904676912812002209750949599851689) := rfl
  have hBridge3 : q11EdgeS001G033082F00LogY = N3.frac (28631542347) (1128143170123) := rfl
  have hInt4 : (1128143170123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1128143170123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1272707012295172119835129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28631542347 : Int) * (28631542347 : Int) * (1272707012295172119835129 : Int) = (819765217168054268409 : Int) * 1128143170123 * 1128143170123 := rfl
  have hBridge8 : (q11EdgeS001G033082F00LogY * q11EdgeS001G033082F00LogY) = N3.frac (819765217168054268409) (1272707012295172119835129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082F00LogY ^ 2) = (q11EdgeS001G033082F00LogY * q11EdgeS001G033082F00LogY) := pow_two q11EdgeS001G033082F00LogY
  have hBridge10 : (q11EdgeS001G033082F00LogY ^ 2) = N3.frac (819765217168054268409) (1272707012295172119835129) := hBridge9.trans hBridge8
  have hInt11 : (2061509359587714143604922676571039603178904676912812002209750949599851689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1272707012295172119835129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2623697417859413307347024848287033669404750356451862510196670109195794483599420793916233532182881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (550894531660983455398883857017325383138121646908435106132341929 : Int) * (819765217168054268409 : Int) * (2623697417859413307347024848287033669404750356451862510196670109195794483599420793916233532182881 : Int) = (451604175383759650237281108812117023334037210951473341878640590517006585411930820961 : Int) * 2061509359587714143604922676571039603178904676912812002209750949599851689 * 1272707012295172119835129 := rfl
  have hBridge15 : (q11EdgeS001G033082F00LogP3 * (q11EdgeS001G033082F00LogY ^ 2)) = N3.frac (451604175383759650237281108812117023334037210951473341878640590517006585411930820961) (2623697417859413307347024848287033669404750356451862510196670109195794483599420793916233532182881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2623697417859413307347024848287033669404750356451862510196670109195794483599420793916233532182881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2623697417859413307347024848287033669404750356451862510196670109195794483599420793916233532182881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (451604175383759650237281108812117023334037210951473341878640590517006585411930820961 : Int) * 2623697417859413307347024848287033669404750356451862510196670109195794483599420793916233532182881 = (451604175383759650237281108812117023334037210951473341878640590517006585411930820961 : Int) * 2623697417859413307347024848287033669404750356451862510196670109195794483599420793916233532182881 := rfl
  have hBridge19 : (q11EdgeS001G033082F00LogP3 * (q11EdgeS001G033082F00LogY ^ 2)) = q11EdgeS001G033082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082F00LogY ^ 2) 3 q11EdgeS001G033082F00LogP3 q11EdgeS001G033082F00LogP4 q11EdgeS001G033082F00LogP3_exact hBridge19
theorem q11EdgeS001G033082F00LogP5_exact : (q11EdgeS001G033082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G033082F00LogP5 := by
  have hBridge1 : q11EdgeS001G033082F00LogP5 = N3.frac (370209394907467797257176304495885723861517727112605726089691646620263331783427788618119519553719617321049) (3339198101850411675102186912659077508497466407713432629863444886088991029341220798790923791245497963457317873793196226649) := rfl
  have hBridge2 : q11EdgeS001G033082F00LogP4 = N3.frac (451604175383759650237281108812117023334037210951473341878640590517006585411930820961) (2623697417859413307347024848287033669404750356451862510196670109195794483599420793916233532182881) := rfl
  have hBridge3 : q11EdgeS001G033082F00LogY = N3.frac (28631542347) (1128143170123) := rfl
  have hInt4 : (1128143170123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1128143170123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1272707012295172119835129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28631542347 : Int) * (28631542347 : Int) * (1272707012295172119835129 : Int) = (819765217168054268409 : Int) * 1128143170123 * 1128143170123 := rfl
  have hBridge8 : (q11EdgeS001G033082F00LogY * q11EdgeS001G033082F00LogY) = N3.frac (819765217168054268409) (1272707012295172119835129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082F00LogY ^ 2) = (q11EdgeS001G033082F00LogY * q11EdgeS001G033082F00LogY) := pow_two q11EdgeS001G033082F00LogY
  have hBridge10 : (q11EdgeS001G033082F00LogY ^ 2) = N3.frac (819765217168054268409) (1272707012295172119835129) := hBridge9.trans hBridge8
  have hInt11 : (2623697417859413307347024848287033669404750356451862510196670109195794483599420793916233532182881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1272707012295172119835129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3339198101850411675102186912659077508497466407713432629863444886088991029341220798790923791245497963457317873793196226649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (451604175383759650237281108812117023334037210951473341878640590517006585411930820961 : Int) * (819765217168054268409 : Int) * (3339198101850411675102186912659077508497466407713432629863444886088991029341220798790923791245497963457317873793196226649 : Int) = (370209394907467797257176304495885723861517727112605726089691646620263331783427788618119519553719617321049 : Int) * 2623697417859413307347024848287033669404750356451862510196670109195794483599420793916233532182881 * 1272707012295172119835129 := rfl
  have hBridge15 : (q11EdgeS001G033082F00LogP4 * (q11EdgeS001G033082F00LogY ^ 2)) = N3.frac (370209394907467797257176304495885723861517727112605726089691646620263331783427788618119519553719617321049) (3339198101850411675102186912659077508497466407713432629863444886088991029341220798790923791245497963457317873793196226649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3339198101850411675102186912659077508497466407713432629863444886088991029341220798790923791245497963457317873793196226649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3339198101850411675102186912659077508497466407713432629863444886088991029341220798790923791245497963457317873793196226649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (370209394907467797257176304495885723861517727112605726089691646620263331783427788618119519553719617321049 : Int) * 3339198101850411675102186912659077508497466407713432629863444886088991029341220798790923791245497963457317873793196226649 = (370209394907467797257176304495885723861517727112605726089691646620263331783427788618119519553719617321049 : Int) * 3339198101850411675102186912659077508497466407713432629863444886088991029341220798790923791245497963457317873793196226649 := rfl
  have hBridge19 : (q11EdgeS001G033082F00LogP4 * (q11EdgeS001G033082F00LogY ^ 2)) = q11EdgeS001G033082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082F00LogY ^ 2) 4 q11EdgeS001G033082F00LogP4 q11EdgeS001G033082F00LogP5 q11EdgeS001G033082F00LogP4_exact hBridge19
theorem q11EdgeS001G033082F00LogP6_exact : (q11EdgeS001G033082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G033082F00LogP6 := by
  have hBridge1 : q11EdgeS001G033082F00LogP6 = N3.frac (303484785013974302758354208981109336705725450389826772541652093414414860765751589798155672325389478190269612616233334171441041) (4249820839667747296261844107038324014876277168281837000906879386728847125459499420238702137644463469426760898632474427136382279413827770796152721) := rfl
  have hBridge2 : q11EdgeS001G033082F00LogP5 = N3.frac (370209394907467797257176304495885723861517727112605726089691646620263331783427788618119519553719617321049) (3339198101850411675102186912659077508497466407713432629863444886088991029341220798790923791245497963457317873793196226649) := rfl
  have hBridge3 : q11EdgeS001G033082F00LogY = N3.frac (28631542347) (1128143170123) := rfl
  have hInt4 : (1128143170123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1128143170123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1272707012295172119835129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28631542347 : Int) * (28631542347 : Int) * (1272707012295172119835129 : Int) = (819765217168054268409 : Int) * 1128143170123 * 1128143170123 := rfl
  have hBridge8 : (q11EdgeS001G033082F00LogY * q11EdgeS001G033082F00LogY) = N3.frac (819765217168054268409) (1272707012295172119835129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082F00LogY ^ 2) = (q11EdgeS001G033082F00LogY * q11EdgeS001G033082F00LogY) := pow_two q11EdgeS001G033082F00LogY
  have hBridge10 : (q11EdgeS001G033082F00LogY ^ 2) = N3.frac (819765217168054268409) (1272707012295172119835129) := hBridge9.trans hBridge8
  have hInt11 : (3339198101850411675102186912659077508497466407713432629863444886088991029341220798790923791245497963457317873793196226649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1272707012295172119835129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4249820839667747296261844107038324014876277168281837000906879386728847125459499420238702137644463469426760898632474427136382279413827770796152721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (370209394907467797257176304495885723861517727112605726089691646620263331783427788618119519553719617321049 : Int) * (819765217168054268409 : Int) * (4249820839667747296261844107038324014876277168281837000906879386728847125459499420238702137644463469426760898632474427136382279413827770796152721 : Int) = (303484785013974302758354208981109336705725450389826772541652093414414860765751589798155672325389478190269612616233334171441041 : Int) * 3339198101850411675102186912659077508497466407713432629863444886088991029341220798790923791245497963457317873793196226649 * 1272707012295172119835129 := rfl
  have hBridge15 : (q11EdgeS001G033082F00LogP5 * (q11EdgeS001G033082F00LogY ^ 2)) = N3.frac (303484785013974302758354208981109336705725450389826772541652093414414860765751589798155672325389478190269612616233334171441041) (4249820839667747296261844107038324014876277168281837000906879386728847125459499420238702137644463469426760898632474427136382279413827770796152721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4249820839667747296261844107038324014876277168281837000906879386728847125459499420238702137644463469426760898632474427136382279413827770796152721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4249820839667747296261844107038324014876277168281837000906879386728847125459499420238702137644463469426760898632474427136382279413827770796152721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (303484785013974302758354208981109336705725450389826772541652093414414860765751589798155672325389478190269612616233334171441041 : Int) * 4249820839667747296261844107038324014876277168281837000906879386728847125459499420238702137644463469426760898632474427136382279413827770796152721 = (303484785013974302758354208981109336705725450389826772541652093414414860765751589798155672325389478190269612616233334171441041 : Int) * 4249820839667747296261844107038324014876277168281837000906879386728847125459499420238702137644463469426760898632474427136382279413827770796152721 := rfl
  have hBridge19 : (q11EdgeS001G033082F00LogP5 * (q11EdgeS001G033082F00LogY ^ 2)) = q11EdgeS001G033082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082F00LogY ^ 2) 5 q11EdgeS001G033082F00LogP5 q11EdgeS001G033082F00LogP6 q11EdgeS001G033082F00LogP5_exact hBridge19
def q11EdgeS001G033082F00LogPositive : QI := ⟨((2342191926289 : Rat) / 1099511627776), ((2342191926291 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G033082F00LogPositive_exact : logPos q11EdgeS001G033082F00LogArgument q11EdgeS001G033082F00LogK = q11EdgeS001G033082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G033082F00LogArgument q11EdgeS001G033082F00LogK q11EdgeS001G033082F00LogDown q11EdgeS001G033082F00LogUp q11EdgeS001G033082F00LogY q11EdgeS001G033082F00LogH0 q11EdgeS001G033082F00LogP6 q11EdgeS001G033082F00LogPositive
    q11EdgeS001G033082F00LogDown_exact q11EdgeS001G033082F00LogUp_exact q11EdgeS001G033082F00LogY_exact q11EdgeS001G033082F00LogH0_exact q11EdgeS001G033082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082F00LogDown = N3.frac (578387356235) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G033082F00LogUp = N3.frac (1156774712471) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G033082F00LogY = N3.frac (28631542347) (1128143170123) := rfl
  have hBridge7 : q11EdgeS001G033082F00LogH0 = N3.frac (1285867397306354660447614417354900794416343312474259668293455186427286872133320429701610613732205123550401684364986436881708) (1285591269212408494914341961373744840771524566969671562497426281144261546296370007534505659629516715931067381410380547259865) := rfl
  have hBridge8 : q11EdgeS001G033082F00LogP6 = N3.frac (303484785013974302758354208981109336705725450389826772541652093414414860765751589798155672325389478190269612616233334171441041) (4249820839667747296261844107038324014876277168281837000906879386728847125459499420238702137644463469426760898632474427136382279413827770796152721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (578387356235 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578387356234 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G033082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1128143170123 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1128143170122 rfl
  have hInt15 : (0 : Int) * 1128143170123 ≤ (28631542347 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28631542347 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G033082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1128143170123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1285591269212408494914341961373744840771524566969671562497426281144261546296370007534505659629516715931067381410380547259865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1450331009931737648900720863642658120688103586128940092111969203838581880728632789987354610164128209612894413207427069405555722185013395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (28631542347 : Int) * (1285867397306354660447614417354900794416343312474259668293455186427286872133320429701610613732205123550401684364986436881708 : Int) * (1450331009931737648900720863642658120688103586128940092111969203838581880728632789987354610164128209612894413207427069405555722185013395 : Int) = (36816366838603567192806678165624573823315474699997019040218235393139643715802338112721900861178290712623692814756236971659265231688676 : Int) * 1128143170123 * 1285591269212408494914341961373744840771524566969671562497426281144261546296370007534505659629516715931067381410380547259865 := rfl
  have hBridge21 : (q11EdgeS001G033082F00LogY * q11EdgeS001G033082F00LogH0) = N3.frac (36816366838603567192806678165624573823315474699997019040218235393139643715802338112721900861178290712623692814756236971659265231688676) (1450331009931737648900720863642658120688103586128940092111969203838581880728632789987354610164128209612894413207427069405555722185013395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1450331009931737648900720863642658120688103586128940092111969203838581880728632789987354610164128209612894413207427069405555722185013395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1450331009931737648900720863642658120688103586128940092111969203838581880728632789987354610164128209612894413207427069405555722185013395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (36816366838603567192806678165624573823315474699997019040218235393139643715802338112721900861178290712623692814756236971659265231688676 : Int) * (1450331009931737648900720863642658120688103586128940092111969203838581880728632789987354610164128209612894413207427069405555722185013395 : Int) = (73632733677207134385613356331249147646630949399994038080436470786279287431604676225443801722356581425247385629512473943318530463377352 : Int) * 1 * 1450331009931737648900720863642658120688103586128940092111969203838581880728632789987354610164128209612894413207427069405555722185013395 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G033082F00LogY * q11EdgeS001G033082F00LogH0)) = N3.frac (73632733677207134385613356331249147646630949399994038080436470786279287431604676225443801722356581425247385629512473943318530463377352) (1450331009931737648900720863642658120688103586128940092111969203838581880728632789987354610164128209612894413207427069405555722185013395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1128143170123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4249820839667747296261844107038324014876277168281837000906879386728847125459499420238702137644463469426760898632474427136382279413827770796152721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4794406354517562144842898878400240990795364336253877139325045737263483691128915578992770014937361714278573129754779955705366681567516423547905970280992354683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28631542347 : Int) * (303484785013974302758354208981109336705725450389826772541652093414414860765751589798155672325389478190269612616233334171441041 : Int) * (4794406354517562144842898878400240990795364336253877139325045737263483691128915578992770014937361714278573129754779955705366681567516423547905970280992354683 : Int) = (8689237473797796236195617442468319696927059710191972896020648733936018906240725490588467314682644808072937336968970166962616323405263227 : Int) * 1128143170123 * 4249820839667747296261844107038324014876277168281837000906879386728847125459499420238702137644463469426760898632474427136382279413827770796152721 := rfl
  have hBridge31 : (q11EdgeS001G033082F00LogY * q11EdgeS001G033082F00LogP6) = N3.frac (8689237473797796236195617442468319696927059710191972896020648733936018906240725490588467314682644808072937336968970166962616323405263227) (4794406354517562144842898878400240990795364336253877139325045737263483691128915578992770014937361714278573129754779955705366681567516423547905970280992354683) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1128143170123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1128143170123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1272707012295172119835129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (28631542347 : Int) * (28631542347 : Int) * (1272707012295172119835129 : Int) = (819765217168054268409 : Int) * 1128143170123 * 1128143170123 := rfl
  have hBridge36 : (q11EdgeS001G033082F00LogY * q11EdgeS001G033082F00LogY) = N3.frac (819765217168054268409) (1272707012295172119835129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G033082F00LogY ^ 2) = (q11EdgeS001G033082F00LogY * q11EdgeS001G033082F00LogY) := pow_two q11EdgeS001G033082F00LogY
  have hBridge38 : (q11EdgeS001G033082F00LogY ^ 2) = N3.frac (819765217168054268409) (1272707012295172119835129) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1272707012295172119835129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1272707012295172119835129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1272707012295172119835129 - (819765217168054268409 : Int) * 1) * (1272707012295172119835129 : Int) = (1271887247078004065566720 : Int) * 1 * 1272707012295172119835129 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G033082F00LogY ^ 2)) = N3.frac (1271887247078004065566720) (1272707012295172119835129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4794406354517562144842898878400240990795364336253877139325045737263483691128915578992770014937361714278573129754779955705366681567516423547905970280992354683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1272707012295172119835129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4791318222269971873711046583507107007957507492142506202077184239159056370701146210552013669849992154832491254855240090538438221954745611201641118873094717440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1271887247078004065566720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (8689237473797796236195617442468319696927059710191972896020648733936018906240725490588467314682644808072937336968970166962616323405263227 : Int) * 1272707012295172119835129 * (4791318222269971873711046583507107007957507492142506202077184239159056370701146210552013669849992154832491254855240090538438221954745611201641118873094717440 : Int) = (8689237473797796236195617442468319696927059710191972896020648733936018906240725490588467314682644808072937336968970166962616323405263227 : Int) * 4794406354517562144842898878400240990795364336253877139325045737263483691128915578992770014937361714278573129754779955705366681567516423547905970280992354683 * (1271887247078004065566720 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G033082F00LogY * q11EdgeS001G033082F00LogP6) / ((1 : Rat) - (q11EdgeS001G033082F00LogY ^ 2))) = N3.frac (8689237473797796236195617442468319696927059710191972896020648733936018906240725490588467314682644808072937336968970166962616323405263227) (4791318222269971873711046583507107007957507492142506202077184239159056370701146210552013669849992154832491254855240090538438221954745611201641118873094717440) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4791318222269971873711046583507107007957507492142506202077184239159056370701146210552013669849992154832491254855240090538438221954745611201641118873094717440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2395659111134985936855523291753553503978753746071253101038592119579528185350573105276006834924996077416245627427620045269219110977372805600820559436547358720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (8689237473797796236195617442468319696927059710191972896020648733936018906240725490588467314682644808072937336968970166962616323405263227 : Int) * (2395659111134985936855523291753553503978753746071253101038592119579528185350573105276006834924996077416245627427620045269219110977372805600820559436547358720 : Int) = (8689237473797796236195617442468319696927059710191972896020648733936018906240725490588467314682644808072937336968970166962616323405263227 : Int) * 1 * 4791318222269971873711046583507107007957507492142506202077184239159056370701146210552013669849992154832491254855240090538438221954745611201641118873094717440 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G033082F00LogY * q11EdgeS001G033082F00LogP6) / ((1 : Rat) - (q11EdgeS001G033082F00LogY ^ 2)))) = N3.frac (8689237473797796236195617442468319696927059710191972896020648733936018906240725490588467314682644808072937336968970166962616323405263227) (2395659111134985936855523291753553503978753746071253101038592119579528185350573105276006834924996077416245627427620045269219110977372805600820559436547358720) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS001G033082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G033082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G033082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G033082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1156774712471 : Int) * 549755813888 - (578387356235 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS001G033082F00LogUp - q11EdgeS001G033082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1156774712470 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (578387356235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1156774712470 : Int) = (1 : Int) * 1099511627776 * (578387356235 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G033082F00LogUp - q11EdgeS001G033082F00LogDown) / q11EdgeS001G033082F00LogDown) = N3.frac (1) (1156774712470) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1450331009931737648900720863642658120688103586128940092111969203838581880728632789987354610164128209612894413207427069405555722185013395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2395659111134985936855523291753553503978753746071253101038592119579528185350573105276006834924996077416245627427620045269219110977372805600820559436547358720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (36893150311478783427575058693004723961272807689497297755994318641524734054398825821250505257844939592210182662385348697145974309051541206252636615322829324288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((73632733677207134385613356331249147646630949399994038080436470786279287431604676225443801722356581425247385629512473943318530463377352 : Int) * 2395659111134985936855523291753553503978753746071253101038592119579528185350573105276006834924996077416245627427620045269219110977372805600820559436547358720 - (8689237473797796236195617442468319696927059710191972896020648733936018906240725490588467314682644808072937336968970166962616323405263227 : Int) * 1450331009931737648900720863642658120688103586128940092111969203838581880728632789987354610164128209612894413207427069405555722185013395) * (36893150311478783427575058693004723961272807689497297755994318641524734054398825821250505257844939592210182662385348697145974309051541206252636615322829324288 : Int) = (1873050698630616427627995849887682837612901259418440546124264179998246641821959205610882115197781742948348796254581149375024666508545634559919482002380804813 : Int) * 1450331009931737648900720863642658120688103586128940092111969203838581880728632789987354610164128209612894413207427069405555722185013395 * 2395659111134985936855523291753553503978753746071253101038592119579528185350573105276006834924996077416245627427620045269219110977372805600820559436547358720 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G033082F00LogY * q11EdgeS001G033082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G033082F00LogY * q11EdgeS001G033082F00LogP6) / ((1 : Rat) - (q11EdgeS001G033082F00LogY ^ 2))))) = N3.frac (1873050698630616427627995849887682837612901259418440546124264179998246641821959205610882115197781742948348796254581149375024666508545634559919482002380804813) (36893150311478783427575058693004723961272807689497297755994318641524734054398825821250505257844939592210182662385348697145974309051541206252636615322829324288) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G033082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (36893150311478783427575058693004723961272807689497297755994318641524734054398825821250505257844939592210182662385348697145974309051541206252636615322829324288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (17592024951686279023921517702581750851284412235973976972577246971857420947265065107941868428156347080330935794060396526883113054776926615835493381177344000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1873050698630616427627995849887682837612901259418440546124264179998246641821959205610882115197781742948348796254581149375024666508545634559919482002380804813 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 36893150311478783427575058693004723961272807689497297755994318641524734054398825821250505257844939592210182662385348697145974309051541206252636615322829324288) * (17592024951686279023921517702581750851284412235973976972577246971857420947265065107941868428156347080330935794060396526883113054776926615835493381177344000000000000000000000 : Int) = (37474727659110058267201321746641424850681460455514560650930089057291986049012886185546283625389943080518519036822263869746972016837901901129128393190978377334887471922385969 : Int) * 36893150311478783427575058693004723961272807689497297755994318641524734054398825821250505257844939592210182662385348697145974309051541206252636615322829324288 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G033082F00LogY * q11EdgeS001G033082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G033082F00LogY * q11EdgeS001G033082F00LogP6) / ((1 : Rat) - (q11EdgeS001G033082F00LogY ^ 2))))) + ((q11EdgeS001G033082F00LogK : Rat) * L2.lo)) = N3.frac (37474727659110058267201321746641424850681460455514560650930089057291986049012886185546283625389943080518519036822263869746972016837901901129128393190978377334887471922385969) (17592024951686279023921517702581750851284412235973976972577246971857420947265065107941868428156347080330935794060396526883113054776926615835493381177344000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1450331009931737648900720863642658120688103586128940092111969203838581880728632789987354610164128209612894413207427069405555722185013395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2395659111134985936855523291753553503978753746071253101038592119579528185350573105276006834924996077416245627427620045269219110977372805600820559436547358720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (184465751557393917137875293465023619806364038447486488779971593207623670271994129106252526289224697961050913311926743485729871545257706031263183076614146621440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((73632733677207134385613356331249147646630949399994038080436470786279287431604676225443801722356581425247385629512473943318530463377352 : Int) * 2395659111134985936855523291753553503978753746071253101038592119579528185350573105276006834924996077416245627427620045269219110977372805600820559436547358720 + (8689237473797796236195617442468319696927059710191972896020648733936018906240725490588467314682644808072937336968970166962616323405263227 : Int) * 1450331009931737648900720863642658120688103586128940092111969203838581880728632789987354610164128209612894413207427069405555722185013395) * (184465751557393917137875293465023619806364038447486488779971593207623670271994129106252526289224697961050913311926743485729871545257706031263183076614146621440 : Int) = (9365253493153082139478121820403274808438631383232323963948088095360797035096975933080557487549980440292367947734033047318355682435949578511840323816314561023 : Int) * 1450331009931737648900720863642658120688103586128940092111969203838581880728632789987354610164128209612894413207427069405555722185013395 * 2395659111134985936855523291753553503978753746071253101038592119579528185350573105276006834924996077416245627427620045269219110977372805600820559436547358720 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G033082F00LogY * q11EdgeS001G033082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G033082F00LogY * q11EdgeS001G033082F00LogP6) / ((1 : Rat) - (q11EdgeS001G033082F00LogY ^ 2))))) = N3.frac (9365253493153082139478121820403274808438631383232323963948088095360797035096975933080557487549980440292367947734033047318355682435949578511840323816314561023) (184465751557393917137875293465023619806364038447486488779971593207623670271994129106252526289224697961050913311926743485729871545257706031263183076614146621440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (184465751557393917137875293465023619806364038447486488779971593207623670271994129106252526289224697961050913311926743485729871545257706031263183076614146621440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1156774712470 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (36893150311478783427575058693004723961272807689497297755994318641524734054398825821250505257844939592210182662385348697145974309051541206252636615322829324288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((9365253493153082139478121820403274808438631383232323963948088095360797035096975933080557487549980440292367947734033047318355682435949578511840323816314561023 : Int) * 1156774712470 + (1 : Int) * 184465751557393917137875293465023619806364038447486488779971593207623670271994129106252526289224697961050913311926743485729871545257706031263183076614146621440) * (36893150311478783427575058693004723961272807689497297755994318641524734054398825821250505257844939592210182662385348697145974309051541206252636615322829324288 : Int) = (1873050698662509544086505461780395257163797147987849629493280297778151779758702024840739467986995380496027559992315290805761426291488073718318371030639193395 : Int) * 184465751557393917137875293465023619806364038447486488779971593207623670271994129106252526289224697961050913311926743485729871545257706031263183076614146621440 * 1156774712470 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G033082F00LogY * q11EdgeS001G033082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G033082F00LogY * q11EdgeS001G033082F00LogP6) / ((1 : Rat) - (q11EdgeS001G033082F00LogY ^ 2))))) + ((q11EdgeS001G033082F00LogUp - q11EdgeS001G033082F00LogDown) / q11EdgeS001G033082F00LogDown)) = N3.frac (1873050698662509544086505461780395257163797147987849629493280297778151779758702024840739467986995380496027559992315290805761426291488073718318371030639193395) (36893150311478783427575058693004723961272807689497297755994318641524734054398825821250505257844939592210182662385348697145974309051541206252636615322829324288) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G033082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (36893150311478783427575058693004723961272807689497297755994318641524734054398825821250505257844939592210182662385348697145974309051541206252636615322829324288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (17592024951686279023921517702581750851284412235973976972577246971857420947265065107941868428156347080330935794060396526883113054776926615835493381177344000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1873050698662509544086505461780395257163797147987849629493280297778151779758702024840739467986995380496027559992315290805761426291488073718318371030639193395 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 36893150311478783427575058693004723961272807689497297755994318641524734054398825821250505257844939592210182662385348697145974309051541206252636615322829324288) * (17592024951686279023921517702581750851284412235973976972577246971857420947265065107941868428156347080330935794060396526883113054776926615835493381177344000000000000000000000 : Int) = (37474727659125266090272414859027722443718885050702903343902670224917602614338015587303729702237215054610730893431259765231594642079228464606566753383951043217359467202636751 : Int) * 36893150311478783427575058693004723961272807689497297755994318641524734054398825821250505257844939592210182662385348697145974309051541206252636615322829324288 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G033082F00LogY * q11EdgeS001G033082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G033082F00LogY * q11EdgeS001G033082F00LogP6) / ((1 : Rat) - (q11EdgeS001G033082F00LogY ^ 2))))) + ((q11EdgeS001G033082F00LogUp - q11EdgeS001G033082F00LogDown) / q11EdgeS001G033082F00LogDown)) + ((q11EdgeS001G033082F00LogK : Rat) * L2.hi)) = N3.frac (37474727659125266090272414859027722443718885050702903343902670224917602614338015587303729702237215054610730893431259765231594642079228464606566753383951043217359467202636751) (17592024951686279023921517702581750851284412235973976972577246971857420947265065107941868428156347080330935794060396526883113054776926615835493381177344000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (17592024951686279023921517702581750851284412235973976972577246971857420947265065107941868428156347080330935794060396526883113054776926615835493381177344000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2342191926289 : Int) * 17592024951686279023921517702581750851284412235973976972577246971857420947265065107941868428156347080330935794060396526883113054776926615835493381177344000000000000000000000 ≤ (37474727659110058267201321746641424850681460455514560650930089057291986049012886185546283625389943080518519036822263869746972016837901901129128393190978377334887471922385969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16152175055256966982055683696647263532738269496789733892531962535739476424451346762563746258929169200991083715362104567630276108164838369038912416704852927172092708933074944 rfl
  have hInt114 : (37474727659110058267201321746641424850681460455514560650930089057291986049012886185546283625389943080518519036822263869746972016837901901129128393190978377334887471922385969 : Int) * 1099511627776 < ((2342191926289 : Int)+1) * 17592024951686279023921517702581750851284412235973976972577246971857420947265065107941868428156347080330935794060396526883113054776926615835493381177344000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1439849896429312041865834005934487318546142739184243080045284436117944522813718345378122169227177879339852078698291959252836946612088246796580964472491072827907291066925055 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G033082F00LogY * q11EdgeS001G033082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G033082F00LogY * q11EdgeS001G033082F00LogP6) / ((1 : Rat) - (q11EdgeS001G033082F00LogY ^ 2))))) + ((q11EdgeS001G033082F00LogK : Rat) * L2.lo))) = N3.frac (2342191926289) 1099511627776 := root129_rdn_cert (2342191926289 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (17592024951686279023921517702581750851284412235973976972577246971857420947265065107941868428156347080330935794060396526883113054776926615835493381177344000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2342191926291 : Int)-1) * 17592024951686279023921517702581750851284412235973976972577246971857420947265065107941868428156347080330935794060396526883113054776926615835493381177344000000000000000000000 < (37474727659125266090272414859027722443718885050702903343902670224917602614338015587303729702237215054610730893431259765231594642079228464606566753383951043217359467202636751 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15281328403397683329654340232595033423846388910813872672279098260145322681352892737511072209885580505064328530501899096916557688054354219682996376238471964495219331249995775 rfl
  have hInt118 : (37474727659125266090272414859027722443718885050702903343902670224917602614338015587303729702237215054610730893431259765231594642079228464606566753383951043217359467202636751 : Int) * 1099511627776 ≤ (2342191926291 : Int) * 17592024951686279023921517702581750851284412235973976972577246971857420947265065107941868428156347080330935794060396526883113054776926615835493381177344000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2310696548288595694267177469986717427438023325160104300298148711712098265912172370430796218270766575266607263558497429966555366722572396152497004938872035504780668750004224 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G033082F00LogY * q11EdgeS001G033082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G033082F00LogY * q11EdgeS001G033082F00LogP6) / ((1 : Rat) - (q11EdgeS001G033082F00LogY ^ 2))))) + ((q11EdgeS001G033082F00LogUp - q11EdgeS001G033082F00LogDown) / q11EdgeS001G033082F00LogDown)) + ((q11EdgeS001G033082F00LogK : Rat) * L2.hi))) = N3.frac (2342191926291) 1099511627776 := root129_rup_cert (2342191926291 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G033082F00LogPositive.lo = N3.frac (2342191926289) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G033082F00LogPositive.hi = N3.frac (2342191926291) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2342191926289 : Int) * 1099511627776 = (2342191926289 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G033082F00LogY * q11EdgeS001G033082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G033082F00LogY * q11EdgeS001G033082F00LogP6) / ((1 : Rat) - (q11EdgeS001G033082F00LogY ^ 2))))) + ((q11EdgeS001G033082F00LogK : Rat) * L2.lo))) = q11EdgeS001G033082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2342191926291 : Int) * 1099511627776 = (2342191926291 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G033082F00LogY * q11EdgeS001G033082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G033082F00LogY * q11EdgeS001G033082F00LogP6) / ((1 : Rat) - (q11EdgeS001G033082F00LogY ^ 2))))) + ((q11EdgeS001G033082F00LogUp - q11EdgeS001G033082F00LogDown) / q11EdgeS001G033082F00LogDown)) + ((q11EdgeS001G033082F00LogK : Rat) * L2.hi))) = q11EdgeS001G033082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G033082F00LogValue : QI := ⟨((2342191926289 : Rat) / 1099511627776), ((2342191926291 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G033082F00LogValue_exact : logI q11EdgeS001G033082F00LogArgument = q11EdgeS001G033082F00LogValue := by
  refine q11LogI082_exact q11EdgeS001G033082F00LogArgument q11EdgeS001G033082F00LogK q11EdgeS001G033082F00LogPositive q11EdgeS001G033082F00LogValue q11EdgeS001G033082F00LogK_exact q11EdgeS001G033082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082F00LogArgument = N3.frac (211758473900196227596949541129423281917707241) (25159491064179920738934272409712206025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25159491064179920738934272409712206025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25159491064179920738934272409712206024999999 rfl
  have hInt7 : (0 : Int) * 25159491064179920738934272409712206025000000 < (211758473900196227596949541129423281917707241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 211758473900196227596949541129423281917707240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G033082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G033082F00LogPositive.lo = N3.frac (2342191926289) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G033082F00LogPositive.hi = N3.frac (2342191926291) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G033082F00LogValue.lo = N3.frac (2342191926289) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G033082F00LogValue.hi = N3.frac (2342191926291) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2342191926289 : Int) * 1099511627776 = (2342191926289 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G033082F00LogPositive.lo = q11EdgeS001G033082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2342191926291 : Int) * 1099511627776 = (2342191926291 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G033082F00LogPositive.hi = q11EdgeS001G033082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G033082F00AtanMagnitude : Rat := ((14537570127693019190829 : Rat) / 646164594050000000000)
def q11EdgeS001G033082F00AtanReduced : Rat := ((646164594050000000000 : Rat) / 14537570127693019190829)
def q11EdgeS001G033082F00AtanRatio : Rat := ((646164594050000000000 : Rat) / 14537570127693019190829)
def q11EdgeS001G033082F00AtanDown : Rat := ((24435496385 : Rat) / 549755813888)
def q11EdgeS001G033082F00AtanUp : Rat := ((48870992771 : Rat) / 1099511627776)
def q11EdgeS001G033082F00AtanIndex : Nat := 0
theorem q11EdgeS001G033082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G033082F00AtanArgument = q11EdgeS001G033082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G033082F00AtanArgument = N3.frac (14537570127693019190829) (646164594050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (646164594050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 646164594049999999999 rfl
  have hInt5 : (0 : Int) * 646164594050000000000 ≤ (14537570127693019190829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14537570127693019190829 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G033082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G033082F00AtanMagnitude = N3.frac (14537570127693019190829) (646164594050000000000) := rfl
  have hInt8 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14537570127693019190829 : Int) * 646164594050000000000 = (14537570127693019190829 : Int) * 646164594050000000000 := rfl
  have hBridge11 : q11EdgeS001G033082F00AtanArgument = q11EdgeS001G033082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G033082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G033082F00AtanMagnitude = q11EdgeS001G033082F00AtanReduced := by
  have hBridge1 : q11EdgeS001G033082F00AtanMagnitude = N3.frac (14537570127693019190829) (646164594050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (646164594050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 646164594049999999999 rfl
  have hInt5 : (1 : Int) * 646164594050000000000 < (14537570127693019190829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13891405533643019190828 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G033082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14537570127693019190829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14537570127693019190829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 646164594050000000000 * (14537570127693019190829 : Int) = (646164594050000000000 : Int) * 1 * (14537570127693019190829 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G033082F00AtanMagnitude) = N3.frac (646164594050000000000) (14537570127693019190829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G033082F00AtanReduced = N3.frac (646164594050000000000) (14537570127693019190829) := rfl
  have hInt14 : (14537570127693019190829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (14537570127693019190829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (646164594050000000000 : Int) * 14537570127693019190829 = (646164594050000000000 : Int) * 14537570127693019190829 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G033082F00AtanMagnitude) = q11EdgeS001G033082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G033082F00AtanIndex_exact : atIdx q11EdgeS001G033082F00AtanReduced = q11EdgeS001G033082F00AtanIndex := by
  have hBridge1 : q11EdgeS001G033082F00AtanReduced = N3.frac (646164594050000000000) (14537570127693019190829) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (14537570127693019190829 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14537570127693019190828 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (646164594050000000000 : Int) * 8 < (1 : Int) * 14537570127693019190829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9368253375293019190828 rfl
  have hBridge13 : q11EdgeS001G033082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G033082F00AtanIndex]
theorem q11EdgeS001G033082F00AtanRatio_exact : (q11EdgeS001G033082F00AtanReduced - (q11EdgeS001G033082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G033082F00AtanReduced * ((q11EdgeS001G033082F00AtanIndex : Rat) / 4)) = q11EdgeS001G033082F00AtanRatio := by
  have hBridge1 : q11EdgeS001G033082F00AtanReduced = N3.frac (646164594050000000000) (14537570127693019190829) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G033082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G033082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G033082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G033082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (14537570127693019190829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14537570127693019190829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((646164594050000000000 : Int) * 1 - (0 : Int) * 14537570127693019190829) * (14537570127693019190829 : Int) = (646164594050000000000 : Int) * 14537570127693019190829 * 1 := rfl
  have hBridge16 : (q11EdgeS001G033082F00AtanReduced - ((q11EdgeS001G033082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (646164594050000000000) (14537570127693019190829) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (14537570127693019190829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (646164594050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 14537570127693019190829 * 1 := rfl
  have hBridge22 : (q11EdgeS001G033082F00AtanReduced * ((q11EdgeS001G033082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G033082F00AtanReduced * ((q11EdgeS001G033082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (14537570127693019190829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14537570127693019190829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (646164594050000000000 : Int) * 1 * (14537570127693019190829 : Int) = (646164594050000000000 : Int) * 14537570127693019190829 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G033082F00AtanReduced - ((q11EdgeS001G033082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G033082F00AtanReduced * ((q11EdgeS001G033082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (646164594050000000000) (14537570127693019190829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G033082F00AtanRatio = N3.frac (646164594050000000000) (14537570127693019190829) := rfl
  have hInt35 : (14537570127693019190829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (14537570127693019190829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (646164594050000000000 : Int) * 14537570127693019190829 = (646164594050000000000 : Int) * 14537570127693019190829 := rfl
  have hBridge38 : ((q11EdgeS001G033082F00AtanReduced - ((q11EdgeS001G033082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G033082F00AtanReduced * ((q11EdgeS001G033082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G033082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G033082F00AtanDown_exact : rdn q11EdgeS001G033082F00AtanRatio = q11EdgeS001G033082F00AtanDown := by
  have hBridge1 : q11EdgeS001G033082F00AtanRatio = N3.frac (646164594050000000000) (14537570127693019190829) := rfl
  have hInt2 : 0 < (14537570127693019190829 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (48870992770 : Int) * 14537570127693019190829 ≤ (646164594050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11280226678324690693670 rfl
  have hInt4 : (646164594050000000000 : Int) * 1099511627776 < ((48870992770 : Int)+1) * 14537570127693019190829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3257343449368328497158 rfl
  have hBridge5 : (rdn q11EdgeS001G033082F00AtanRatio) = N3.frac (48870992770) 1099511627776 := root129_rdn_cert (48870992770 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G033082F00AtanDown = N3.frac (24435496385) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (48870992770 : Int) * 549755813888 = (24435496385 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G033082F00AtanRatio) = q11EdgeS001G033082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G033082F00AtanUp_exact : rup q11EdgeS001G033082F00AtanRatio = q11EdgeS001G033082F00AtanUp := by
  have hBridge1 : q11EdgeS001G033082F00AtanRatio = N3.frac (646164594050000000000) (14537570127693019190829) := rfl
  have hInt2 : 0 < (14537570127693019190829 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((48870992771 : Int)-1) * 14537570127693019190829 < (646164594050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11280226678324690693669 rfl
  have hInt4 : (646164594050000000000 : Int) * 1099511627776 ≤ (48870992771 : Int) * 14537570127693019190829 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3257343449368328497159 rfl
  have hBridge5 : (rup q11EdgeS001G033082F00AtanRatio) = N3.frac (48870992771) 1099511627776 := root129_rup_cert (48870992771 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G033082F00AtanUp = N3.frac (48870992771) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (48870992771 : Int) * 1099511627776 = (48870992771 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G033082F00AtanRatio) = q11EdgeS001G033082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G033082F00AtanH0 : Rat := ((1746408306338061566468569715215245566614832705479497816996420969938850341264951686757125600323126949302669003783144360257 : Rat) / (693 * 2 ^ 390))
def q11EdgeS001G033082F00AtanH1 : Rat := ((1925113095409910503576991344501698400517097594604774128332697786934711270254093929140377509237311 : Rat) / (693 * 2 ^ 312))
def q11EdgeS001G033082F00AtanH2 : Rat := ((19104684585268780170246264820297995605289171592682494992327155174353869637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G033082F00AtanH3 : Rat := ((9029168388500800475563906508838166995389771090239 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G033082F00AtanH4 : Rat := ((3319172162587998097827959 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G033082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G033082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G033082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G033082F00AtanP1 : Rat := ((597093483581348068225 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G033082F00AtanP2 : Rat := ((356520628135309575121539331778939254650625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G033082F00AtanP3 : Rat := ((212876143821922367941395873342631835722809317807637191038890625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G033082F00AtanP4 : Rat := ((127106958285995693411797438904627056156141829349456757875247564899421220690812890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G033082F00AtanP5 : Rat := ((75894736510414263359769539521661274308514715838700406179043542657010688744302978033754770844771962890625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G033082F00AtanP6 : Rat := ((45316252608491776741138786028983304205205040598931744440773122320443403512378309216124414945609688537095761263981230712890625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G033082F00AtanH6_exact : hsum (-q11EdgeS001G033082F00AtanDown ^ 2) 6 0 = q11EdgeS001G033082F00AtanH6 := by
  have hBridge1 : q11EdgeS001G033082F00AtanDown = N3.frac (24435496385) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24435496385 : Int) * (24435496385 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (597093483581348068225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G033082F00AtanDown * q11EdgeS001G033082F00AtanDown) = N3.frac (597093483581348068225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F00AtanDown ^ 2) = (q11EdgeS001G033082F00AtanDown * q11EdgeS001G033082F00AtanDown) := pow_two q11EdgeS001G033082F00AtanDown
  have hBridge8 : (q11EdgeS001G033082F00AtanDown ^ 2) = N3.frac (597093483581348068225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082F00AtanDown ^ 2)) = N3.frac (-597093483581348068225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (597093483581348068225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G033082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G033082F00AtanH5_exact : hsum (-q11EdgeS001G033082F00AtanDown ^ 2) 5 1 = q11EdgeS001G033082F00AtanH5 := by
  have hBridge1 : q11EdgeS001G033082F00AtanDown = N3.frac (24435496385) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24435496385 : Int) * (24435496385 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (597093483581348068225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G033082F00AtanDown * q11EdgeS001G033082F00AtanDown) = N3.frac (597093483581348068225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F00AtanDown ^ 2) = (q11EdgeS001G033082F00AtanDown * q11EdgeS001G033082F00AtanDown) := pow_two q11EdgeS001G033082F00AtanDown
  have hBridge8 : (q11EdgeS001G033082F00AtanDown ^ 2) = N3.frac (597093483581348068225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082F00AtanDown ^ 2)) = N3.frac (-597093483581348068225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (597093483581348068225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-597093483581348068225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G033082F00AtanDown ^ 2)) * q11EdgeS001G033082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G033082F00AtanDown ^ 2)) * q11EdgeS001G033082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G033082F00AtanDown ^ 2)) * q11EdgeS001G033082F00AtanH6)) = q11EdgeS001G033082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082F00AtanDown ^ 2) 5 0 q11EdgeS001G033082F00AtanH6 q11EdgeS001G033082F00AtanH5 q11EdgeS001G033082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3f0468715951cb8b : q11EdgeS001G033082F00AtanH4 = N3.frac (3319172162587998097827959) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G033082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F00AtanH4_exact : hsum (-q11EdgeS001G033082F00AtanDown ^ 2) 4 2 = q11EdgeS001G033082F00AtanH4 := by
  have hBridge1 : q11EdgeS001G033082F00AtanDown = N3.frac (24435496385) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24435496385 : Int) * (24435496385 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (597093483581348068225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G033082F00AtanDown * q11EdgeS001G033082F00AtanDown) = N3.frac (597093483581348068225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F00AtanDown ^ 2) = (q11EdgeS001G033082F00AtanDown * q11EdgeS001G033082F00AtanDown) := pow_two q11EdgeS001G033082F00AtanDown
  have hBridge8 : (q11EdgeS001G033082F00AtanDown ^ 2) = N3.frac (597093483581348068225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082F00AtanDown ^ 2)) = N3.frac (-597093483581348068225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (597093483581348068225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082F00AtanH4 = N3.frac (3319172162587998097827959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3f0468715951cb8b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-597093483581348068225 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-597093483581348068225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G033082F00AtanDown ^ 2)) * q11EdgeS001G033082F00AtanH5) = N3.frac (-597093483581348068225) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-597093483581348068225 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3319172162587998097827959 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G033082F00AtanDown ^ 2)) * q11EdgeS001G033082F00AtanH5)) = N3.frac (3319172162587998097827959) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3319172162587998097827959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3319172162587998097827959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G033082F00AtanDown ^ 2)) * q11EdgeS001G033082F00AtanH5)) = q11EdgeS001G033082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082F00AtanDown ^ 2) 4 1 q11EdgeS001G033082F00AtanH5 q11EdgeS001G033082F00AtanH4 q11EdgeS001G033082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_74067daf52581eb3 : q11EdgeS001G033082F00AtanH3 = N3.frac (9029168388500800475563906508838166995389771090239) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G033082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F00AtanH3_exact : hsum (-q11EdgeS001G033082F00AtanDown ^ 2) 3 3 = q11EdgeS001G033082F00AtanH3 := by
  have hBridge1 : q11EdgeS001G033082F00AtanDown = N3.frac (24435496385) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24435496385 : Int) * (24435496385 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (597093483581348068225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G033082F00AtanDown * q11EdgeS001G033082F00AtanDown) = N3.frac (597093483581348068225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F00AtanDown ^ 2) = (q11EdgeS001G033082F00AtanDown * q11EdgeS001G033082F00AtanDown) := pow_two q11EdgeS001G033082F00AtanDown
  have hBridge8 : (q11EdgeS001G033082F00AtanDown ^ 2) = N3.frac (597093483581348068225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082F00AtanDown ^ 2)) = N3.frac (-597093483581348068225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (597093483581348068225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082F00AtanH3 = N3.frac (9029168388500800475563906508838166995389771090239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_74067daf52581eb3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082F00AtanH4 = N3.frac (3319172162587998097827959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3f0468715951cb8b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-597093483581348068225 : Int) * (3319172162587998097827959 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1981856069165904403056199084833455533044502775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082F00AtanDown ^ 2)) * q11EdgeS001G033082F00AtanH4) = N3.frac (-1981856069165904403056199084833455533044502775) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1981856069165904403056199084833455533044502775 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9029168388500800475563906508838166995389771090239 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G033082F00AtanDown ^ 2)) * q11EdgeS001G033082F00AtanH4)) = N3.frac (9029168388500800475563906508838166995389771090239) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9029168388500800475563906508838166995389771090239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9029168388500800475563906508838166995389771090239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G033082F00AtanDown ^ 2)) * q11EdgeS001G033082F00AtanH4)) = q11EdgeS001G033082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082F00AtanDown ^ 2) 3 2 q11EdgeS001G033082F00AtanH4 q11EdgeS001G033082F00AtanH3 q11EdgeS001G033082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f1861a45e332a1a2 : q11EdgeS001G033082F00AtanH2 = N3.frac (19104684585268780170246264820297995605289171592682494992327155174353869637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G033082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F00AtanH2_exact : hsum (-q11EdgeS001G033082F00AtanDown ^ 2) 2 4 = q11EdgeS001G033082F00AtanH2 := by
  have hBridge1 : q11EdgeS001G033082F00AtanDown = N3.frac (24435496385) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24435496385 : Int) * (24435496385 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (597093483581348068225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G033082F00AtanDown * q11EdgeS001G033082F00AtanDown) = N3.frac (597093483581348068225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F00AtanDown ^ 2) = (q11EdgeS001G033082F00AtanDown * q11EdgeS001G033082F00AtanDown) := pow_two q11EdgeS001G033082F00AtanDown
  have hBridge8 : (q11EdgeS001G033082F00AtanDown ^ 2) = N3.frac (597093483581348068225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082F00AtanDown ^ 2)) = N3.frac (-597093483581348068225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (597093483581348068225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082F00AtanH2 = N3.frac (19104684585268780170246264820297995605289171592682494992327155174353869637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f1861a45e332a1a2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082F00AtanH3 = N3.frac (9029168388500800475563906508838166995389771090239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_74067daf52581eb3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-597093483581348068225 : Int) * (9029168388500800475563906508838166995389771090239 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-5391257606932529704575685986783789781060495634763307716672394803555775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082F00AtanDown ^ 2)) * q11EdgeS001G033082F00AtanH3) = N3.frac (-5391257606932529704575685986783789781060495634763307716672394803555775) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-5391257606932529704575685986783789781060495634763307716672394803555775 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19104684585268780170246264820297995605289171592682494992327155174353869637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G033082F00AtanDown ^ 2)) * q11EdgeS001G033082F00AtanH3)) = N3.frac (19104684585268780170246264820297995605289171592682494992327155174353869637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19104684585268780170246264820297995605289171592682494992327155174353869637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19104684585268780170246264820297995605289171592682494992327155174353869637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G033082F00AtanDown ^ 2)) * q11EdgeS001G033082F00AtanH3)) = q11EdgeS001G033082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082F00AtanDown ^ 2) 2 3 q11EdgeS001G033082F00AtanH3 q11EdgeS001G033082F00AtanH2 q11EdgeS001G033082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1da3018433b4ec15 : q11EdgeS001G033082F00AtanH1 = N3.frac (1925113095409910503576991344501698400517097594604774128332697786934711270254093929140377509237311) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G033082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F00AtanH1_exact : hsum (-q11EdgeS001G033082F00AtanDown ^ 2) 1 5 = q11EdgeS001G033082F00AtanH1 := by
  have hBridge1 : q11EdgeS001G033082F00AtanDown = N3.frac (24435496385) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24435496385 : Int) * (24435496385 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (597093483581348068225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G033082F00AtanDown * q11EdgeS001G033082F00AtanDown) = N3.frac (597093483581348068225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F00AtanDown ^ 2) = (q11EdgeS001G033082F00AtanDown * q11EdgeS001G033082F00AtanDown) := pow_two q11EdgeS001G033082F00AtanDown
  have hBridge8 : (q11EdgeS001G033082F00AtanDown ^ 2) = N3.frac (597093483581348068225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082F00AtanDown ^ 2)) = N3.frac (-597093483581348068225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (597093483581348068225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082F00AtanH1 = N3.frac (1925113095409910503576991344501698400517097594604774128332697786934711270254093929140377509237311) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1da3018433b4ec15
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082F00AtanH2 = N3.frac (19104684585268780170246264820297995605289171592682494992327155174353869637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f1861a45e332a1a2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-597093483581348068225 : Int) * (19104684585268780170246264820297995605289171592682494992327155174353869637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-2281456534348203584141523174733390393936564240486769549203038873619810430780942169404686396865 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082F00AtanDown ^ 2)) * q11EdgeS001G033082F00AtanH2) = N3.frac (-2281456534348203584141523174733390393936564240486769549203038873619810430780942169404686396865) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-2281456534348203584141523174733390393936564240486769549203038873619810430780942169404686396865 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1925113095409910503576991344501698400517097594604774128332697786934711270254093929140377509237311 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G033082F00AtanDown ^ 2)) * q11EdgeS001G033082F00AtanH2)) = N3.frac (1925113095409910503576991344501698400517097594604774128332697786934711270254093929140377509237311) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1925113095409910503576991344501698400517097594604774128332697786934711270254093929140377509237311 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1925113095409910503576991344501698400517097594604774128332697786934711270254093929140377509237311 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G033082F00AtanDown ^ 2)) * q11EdgeS001G033082F00AtanH2)) = q11EdgeS001G033082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082F00AtanDown ^ 2) 1 4 q11EdgeS001G033082F00AtanH2 q11EdgeS001G033082F00AtanH1 q11EdgeS001G033082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_98e4430edf7b3b57 : q11EdgeS001G033082F00AtanH0 = N3.frac (1746408306338061566468569715215245566614832705479497816996420969938850341264951686757125600323126949302669003783144360257) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G033082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F00AtanH0_exact : hsum (-q11EdgeS001G033082F00AtanDown ^ 2) 0 6 = q11EdgeS001G033082F00AtanH0 := by
  have hBridge1 : q11EdgeS001G033082F00AtanDown = N3.frac (24435496385) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24435496385 : Int) * (24435496385 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (597093483581348068225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G033082F00AtanDown * q11EdgeS001G033082F00AtanDown) = N3.frac (597093483581348068225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082F00AtanDown ^ 2) = (q11EdgeS001G033082F00AtanDown * q11EdgeS001G033082F00AtanDown) := pow_two q11EdgeS001G033082F00AtanDown
  have hBridge8 : (q11EdgeS001G033082F00AtanDown ^ 2) = N3.frac (597093483581348068225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082F00AtanDown ^ 2)) = N3.frac (-597093483581348068225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (597093483581348068225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082F00AtanH0 = N3.frac (1746408306338061566468569715215245566614832705479497816996420969938850341264951686757125600323126949302669003783144360257) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_98e4430edf7b3b57
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082F00AtanH1 = N3.frac (1925113095409910503576991344501698400517097594604774128332697786934711270254093929140377509237311) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1da3018433b4ec15
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-597093483581348068225 : Int) * (1925113095409910503576991344501698400517097594604774128332697786934711270254093929140377509237311 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-1149472484426375554430271306323992868063890644185673620421739126255910744492598280319936613528829198386560842943542975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082F00AtanDown ^ 2)) * q11EdgeS001G033082F00AtanH1) = N3.frac (-1149472484426375554430271306323992868063890644185673620421739126255910744492598280319936613528829198386560842943542975) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-1149472484426375554430271306323992868063890644185673620421739126255910744492598280319936613528829198386560842943542975 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1746408306338061566468569715215245566614832705479497816996420969938850341264951686757125600323126949302669003783144360257 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G033082F00AtanDown ^ 2)) * q11EdgeS001G033082F00AtanH1)) = N3.frac (1746408306338061566468569715215245566614832705479497816996420969938850341264951686757125600323126949302669003783144360257) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1746408306338061566468569715215245566614832705479497816996420969938850341264951686757125600323126949302669003783144360257 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1746408306338061566468569715215245566614832705479497816996420969938850341264951686757125600323126949302669003783144360257 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G033082F00AtanDown ^ 2)) * q11EdgeS001G033082F00AtanH1)) = q11EdgeS001G033082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082F00AtanDown ^ 2) 0 5 q11EdgeS001G033082F00AtanH1 q11EdgeS001G033082F00AtanH0 q11EdgeS001G033082F00AtanH1_exact hBridge33
theorem q11EdgeS001G033082F00AtanP0_exact : (q11EdgeS001G033082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G033082F00AtanP0 := by
  have hBridge1 : q11EdgeS001G033082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G033082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_508609cc271ccd41 : q11EdgeS001G033082F00AtanP1 = N3.frac (597093483581348068225) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G033082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F00AtanP1_exact : (q11EdgeS001G033082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G033082F00AtanP1 := by
  have hBridge1 : q11EdgeS001G033082F00AtanP1 = N3.frac (597093483581348068225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_508609cc271ccd41
  have hBridge2 : q11EdgeS001G033082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G033082F00AtanDown = N3.frac (24435496385) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24435496385 : Int) * (24435496385 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (597093483581348068225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G033082F00AtanDown * q11EdgeS001G033082F00AtanDown) = N3.frac (597093483581348068225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082F00AtanDown ^ 2) = (q11EdgeS001G033082F00AtanDown * q11EdgeS001G033082F00AtanDown) := pow_two q11EdgeS001G033082F00AtanDown
  have hBridge10 : (q11EdgeS001G033082F00AtanDown ^ 2) = N3.frac (597093483581348068225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (597093483581348068225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (597093483581348068225 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082F00AtanP0 * (q11EdgeS001G033082F00AtanDown ^ 2)) = N3.frac (597093483581348068225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (597093483581348068225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (597093483581348068225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082F00AtanP0 * (q11EdgeS001G033082F00AtanDown ^ 2)) = q11EdgeS001G033082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082F00AtanDown ^ 2) 0 q11EdgeS001G033082F00AtanP0 q11EdgeS001G033082F00AtanP1 q11EdgeS001G033082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ec5dbab515326f16 : q11EdgeS001G033082F00AtanP2 = N3.frac (356520628135309575121539331778939254650625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G033082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F00AtanP2_exact : (q11EdgeS001G033082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G033082F00AtanP2 := by
  have hBridge1 : q11EdgeS001G033082F00AtanP2 = N3.frac (356520628135309575121539331778939254650625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ec5dbab515326f16
  have hBridge2 : q11EdgeS001G033082F00AtanP1 = N3.frac (597093483581348068225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_508609cc271ccd41
  have hBridge3 : q11EdgeS001G033082F00AtanDown = N3.frac (24435496385) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24435496385 : Int) * (24435496385 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (597093483581348068225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G033082F00AtanDown * q11EdgeS001G033082F00AtanDown) = N3.frac (597093483581348068225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082F00AtanDown ^ 2) = (q11EdgeS001G033082F00AtanDown * q11EdgeS001G033082F00AtanDown) := pow_two q11EdgeS001G033082F00AtanDown
  have hBridge10 : (q11EdgeS001G033082F00AtanDown ^ 2) = N3.frac (597093483581348068225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (597093483581348068225 : Int) * (597093483581348068225 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (356520628135309575121539331778939254650625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082F00AtanP1 * (q11EdgeS001G033082F00AtanDown ^ 2)) = N3.frac (356520628135309575121539331778939254650625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (356520628135309575121539331778939254650625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (356520628135309575121539331778939254650625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082F00AtanP1 * (q11EdgeS001G033082F00AtanDown ^ 2)) = q11EdgeS001G033082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082F00AtanDown ^ 2) 1 q11EdgeS001G033082F00AtanP1 q11EdgeS001G033082F00AtanP2 q11EdgeS001G033082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_47a11a2f214e86b1 : q11EdgeS001G033082F00AtanP3 = N3.frac (212876143821922367941395873342631835722809317807637191038890625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G033082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F00AtanP3_exact : (q11EdgeS001G033082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G033082F00AtanP3 := by
  have hBridge1 : q11EdgeS001G033082F00AtanP3 = N3.frac (212876143821922367941395873342631835722809317807637191038890625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_47a11a2f214e86b1
  have hBridge2 : q11EdgeS001G033082F00AtanP2 = N3.frac (356520628135309575121539331778939254650625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ec5dbab515326f16
  have hBridge3 : q11EdgeS001G033082F00AtanDown = N3.frac (24435496385) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24435496385 : Int) * (24435496385 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (597093483581348068225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G033082F00AtanDown * q11EdgeS001G033082F00AtanDown) = N3.frac (597093483581348068225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082F00AtanDown ^ 2) = (q11EdgeS001G033082F00AtanDown * q11EdgeS001G033082F00AtanDown) := pow_two q11EdgeS001G033082F00AtanDown
  have hBridge10 : (q11EdgeS001G033082F00AtanDown ^ 2) = N3.frac (597093483581348068225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (356520628135309575121539331778939254650625 : Int) * (597093483581348068225 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (212876143821922367941395873342631835722809317807637191038890625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082F00AtanP2 * (q11EdgeS001G033082F00AtanDown ^ 2)) = N3.frac (212876143821922367941395873342631835722809317807637191038890625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (212876143821922367941395873342631835722809317807637191038890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (212876143821922367941395873342631835722809317807637191038890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082F00AtanP2 * (q11EdgeS001G033082F00AtanDown ^ 2)) = q11EdgeS001G033082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082F00AtanDown ^ 2) 2 q11EdgeS001G033082F00AtanP2 q11EdgeS001G033082F00AtanP3 q11EdgeS001G033082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_323a8a498499a27a : q11EdgeS001G033082F00AtanP4 = N3.frac (127106958285995693411797438904627056156141829349456757875247564899421220690812890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G033082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F00AtanP4_exact : (q11EdgeS001G033082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G033082F00AtanP4 := by
  have hBridge1 : q11EdgeS001G033082F00AtanP4 = N3.frac (127106958285995693411797438904627056156141829349456757875247564899421220690812890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_323a8a498499a27a
  have hBridge2 : q11EdgeS001G033082F00AtanP3 = N3.frac (212876143821922367941395873342631835722809317807637191038890625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_47a11a2f214e86b1
  have hBridge3 : q11EdgeS001G033082F00AtanDown = N3.frac (24435496385) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24435496385 : Int) * (24435496385 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (597093483581348068225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G033082F00AtanDown * q11EdgeS001G033082F00AtanDown) = N3.frac (597093483581348068225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082F00AtanDown ^ 2) = (q11EdgeS001G033082F00AtanDown * q11EdgeS001G033082F00AtanDown) := pow_two q11EdgeS001G033082F00AtanDown
  have hBridge10 : (q11EdgeS001G033082F00AtanDown ^ 2) = N3.frac (597093483581348068225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (212876143821922367941395873342631835722809317807637191038890625 : Int) * (597093483581348068225 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (127106958285995693411797438904627056156141829349456757875247564899421220690812890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082F00AtanP3 * (q11EdgeS001G033082F00AtanDown ^ 2)) = N3.frac (127106958285995693411797438904627056156141829349456757875247564899421220690812890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (127106958285995693411797438904627056156141829349456757875247564899421220690812890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (127106958285995693411797438904627056156141829349456757875247564899421220690812890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082F00AtanP3 * (q11EdgeS001G033082F00AtanDown ^ 2)) = q11EdgeS001G033082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082F00AtanDown ^ 2) 3 q11EdgeS001G033082F00AtanP3 q11EdgeS001G033082F00AtanP4 q11EdgeS001G033082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3a53260f5d9a139c : q11EdgeS001G033082F00AtanP5 = N3.frac (75894736510414263359769539521661274308514715838700406179043542657010688744302978033754770844771962890625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G033082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F00AtanP5_exact : (q11EdgeS001G033082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G033082F00AtanP5 := by
  have hBridge1 : q11EdgeS001G033082F00AtanP5 = N3.frac (75894736510414263359769539521661274308514715838700406179043542657010688744302978033754770844771962890625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3a53260f5d9a139c
  have hBridge2 : q11EdgeS001G033082F00AtanP4 = N3.frac (127106958285995693411797438904627056156141829349456757875247564899421220690812890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_323a8a498499a27a
  have hBridge3 : q11EdgeS001G033082F00AtanDown = N3.frac (24435496385) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24435496385 : Int) * (24435496385 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (597093483581348068225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G033082F00AtanDown * q11EdgeS001G033082F00AtanDown) = N3.frac (597093483581348068225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082F00AtanDown ^ 2) = (q11EdgeS001G033082F00AtanDown * q11EdgeS001G033082F00AtanDown) := pow_two q11EdgeS001G033082F00AtanDown
  have hBridge10 : (q11EdgeS001G033082F00AtanDown ^ 2) = N3.frac (597093483581348068225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (127106958285995693411797438904627056156141829349456757875247564899421220690812890625 : Int) * (597093483581348068225 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (75894736510414263359769539521661274308514715838700406179043542657010688744302978033754770844771962890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082F00AtanP4 * (q11EdgeS001G033082F00AtanDown ^ 2)) = N3.frac (75894736510414263359769539521661274308514715838700406179043542657010688744302978033754770844771962890625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (75894736510414263359769539521661274308514715838700406179043542657010688744302978033754770844771962890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (75894736510414263359769539521661274308514715838700406179043542657010688744302978033754770844771962890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082F00AtanP4 * (q11EdgeS001G033082F00AtanDown ^ 2)) = q11EdgeS001G033082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082F00AtanDown ^ 2) 4 q11EdgeS001G033082F00AtanP4 q11EdgeS001G033082F00AtanP5 q11EdgeS001G033082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b0e339d306db3610 : q11EdgeS001G033082F00AtanP6 = N3.frac (45316252608491776741138786028983304205205040598931744440773122320443403512378309216124414945609688537095761263981230712890625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G033082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F00AtanP6_exact : (q11EdgeS001G033082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G033082F00AtanP6 := by
  have hBridge1 : q11EdgeS001G033082F00AtanP6 = N3.frac (45316252608491776741138786028983304205205040598931744440773122320443403512378309216124414945609688537095761263981230712890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b0e339d306db3610
  have hBridge2 : q11EdgeS001G033082F00AtanP5 = N3.frac (75894736510414263359769539521661274308514715838700406179043542657010688744302978033754770844771962890625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3a53260f5d9a139c
  have hBridge3 : q11EdgeS001G033082F00AtanDown = N3.frac (24435496385) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24435496385 : Int) * (24435496385 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (597093483581348068225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G033082F00AtanDown * q11EdgeS001G033082F00AtanDown) = N3.frac (597093483581348068225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082F00AtanDown ^ 2) = (q11EdgeS001G033082F00AtanDown * q11EdgeS001G033082F00AtanDown) := pow_two q11EdgeS001G033082F00AtanDown
  have hBridge10 : (q11EdgeS001G033082F00AtanDown ^ 2) = N3.frac (597093483581348068225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (75894736510414263359769539521661274308514715838700406179043542657010688744302978033754770844771962890625 : Int) * (597093483581348068225 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (45316252608491776741138786028983304205205040598931744440773122320443403512378309216124414945609688537095761263981230712890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082F00AtanP5 * (q11EdgeS001G033082F00AtanDown ^ 2)) = N3.frac (45316252608491776741138786028983304205205040598931744440773122320443403512378309216124414945609688537095761263981230712890625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (45316252608491776741138786028983304205205040598931744440773122320443403512378309216124414945609688537095761263981230712890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (45316252608491776741138786028983304205205040598931744440773122320443403512378309216124414945609688537095761263981230712890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082F00AtanP5 * (q11EdgeS001G033082F00AtanDown ^ 2)) = q11EdgeS001G033082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082F00AtanDown ^ 2) 5 q11EdgeS001G033082F00AtanP5 q11EdgeS001G033082F00AtanP6 q11EdgeS001G033082F00AtanP5_exact hBridge19
def q11EdgeS001G033082F00AtanSeries : QI := ⟨((167667916689653321121019233984171560535365955105684079269421291607590327817868481147640588775471257117638041142074677789465837120980790215678717692462379915 : Rat) / (9009 * 2 ^ 507)), ((167667916693086407700913067489386382748010047169731570074582285288009963313140675632489571883438297136276140359039638822048009104848852668217772109250022517 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS001G033082F00AtanShifted : QI := ⟨((167667916689653321121019233984171560535365955105684079269421291607590327817868481147640588775471257117638041142074677789465837120980790215678717692462379915 : Rat) / (9009 * 2 ^ 507)), ((167667916693086407700913067489386382748010047169731570074582285288009963313140675632489571883438297136276140359039638822048009104848852668217772109250022517 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS001G033082F00AtanPositive : QI := ⟨((549473148898391800534455003857055246565430140800174868463963507684724810424627585166484217713139807209426224431649279913613383298191315055465773917892017668126310296194971 : Rat) / (859165191650390625 * 2 ^ 507)), ((549473148898719205185979301393580789889051064861990911258481560713195126046564705272548341582647144434405802696314308121937478870829195686680026285473351473768548864618597 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G033082F00AtanValue : QI := ⟨((209783747345 : Rat) / 137438953472), ((839134989381 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_8c1d4410c0ebd30d : q11EdgeS001G033082F00AtanSeries.lo = N3.frac (167667916689653321121019233984171560535365955105684079269421291607590327817868481147640588775471257117638041142074677789465837120980790215678717692462379915) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G033082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7348217c2c5be4a8 : q11EdgeS001G033082F00AtanSeries.hi = N3.frac (167667916693086407700913067489386382748010047169731570074582285288009963313140675632489571883438297136276140359039638822048009104848852668217772109250022517) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G033082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F00AtanSeries_exact : atser q11EdgeS001G033082F00AtanRatio = q11EdgeS001G033082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G033082F00AtanRatio q11EdgeS001G033082F00AtanDown q11EdgeS001G033082F00AtanUp q11EdgeS001G033082F00AtanH0 q11EdgeS001G033082F00AtanP6 q11EdgeS001G033082F00AtanSeries
    q11EdgeS001G033082F00AtanDown_exact q11EdgeS001G033082F00AtanUp_exact q11EdgeS001G033082F00AtanH0_exact q11EdgeS001G033082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082F00AtanDown = N3.frac (24435496385) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G033082F00AtanUp = N3.frac (48870992771) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G033082F00AtanH0 = N3.frac (1746408306338061566468569715215245566614832705479497816996420969938850341264951686757125600323126949302669003783144360257) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_98e4430edf7b3b57
  have hBridge7 : q11EdgeS001G033082F00AtanP6 = N3.frac (45316252608491776741138786028983304205205040598931744440773122320443403512378309216124414945609688537095761263981230712890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b0e339d306db3610
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (24435496385 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24435496385 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G033082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (24435496385 : Int) * (1746408306338061566468569715215245566614832705479497816996420969938850341264951686757125600323126949302669003783144360257 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (42674353856257675995350172492262612539904021262124038598831436168878971185035743268953394979686723401581446712794575338993061170945 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G033082F00AtanDown * q11EdgeS001G033082F00AtanH0) = N3.frac (42674353856257675995350172492262612539904021262124038598831436168878971185035743268953394979686723401581446712794575338993061170945) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (24435496385 : Int) * (45316252608491776741138786028983304205205040598931744440773122320443403512378309216124414945609688537095761263981230712890625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1107325126796547630860323886794510035131643067738974876144255477066357598123816477603020325113685515869179412764836393792689840087890625 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G033082F00AtanDown * q11EdgeS001G033082F00AtanP6) = N3.frac (1107325126796547630860323886794510035131643067738974876144255477066357598123816477603020325113685515869179412764836393792689840087890625) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1107325126796547630860323886794510035131643067738974876144255477066357598123816477603020325113685515869179412764836393792689840087890625 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1107325126796547630860323886794510035131643067738974876144255477066357598123816477603020325113685515869179412764836393792689840087890625 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G033082F00AtanDown * q11EdgeS001G033082F00AtanP6) / (13 : Rat)) = N3.frac (1107325126796547630860323886794510035131643067738974876144255477066357598123816477603020325113685515869179412764836393792689840087890625) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((42674353856257675995350172492262612539904021262124038598831436168878971185035743268953394979686723401581446712794575338993061170945 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1107325126796547630860323886794510035131643067738974876144255477066357598123816477603020325113685515869179412764836393792689840087890625 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (167667916689653321121019233984171560535365955105684079269421291607590327817868481147640588775471257117638041142074677789465837120980790215678717692462379915 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G033082F00AtanDown * q11EdgeS001G033082F00AtanH0) - ((q11EdgeS001G033082F00AtanDown * q11EdgeS001G033082F00AtanP6) / (13 : Rat))) = N3.frac (167667916689653321121019233984171560535365955105684079269421291607590327817868481147640588775471257117638041142074677789465837120980790215678717692462379915) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((42674353856257675995350172492262612539904021262124038598831436168878971185035743268953394979686723401581446712794575338993061170945 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1107325126796547630860323886794510035131643067738974876144255477066357598123816477603020325113685515869179412764836393792689840087890625 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (167667916689653322655771859724186576907774862202874987961878583493809506153806572361612219775080895075424211749642802784148503213044032012346836054278786165 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G033082F00AtanDown * q11EdgeS001G033082F00AtanH0) + ((q11EdgeS001G033082F00AtanDown * q11EdgeS001G033082F00AtanP6) / (13 : Rat))) = N3.frac (167667916689653322655771859724186576907774862202874987961878583493809506153806572361612219775080895075424211749642802784148503213044032012346836054278786165) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((48870992771 : Int) * 549755813888 - (24435496385 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G033082F00AtanUp - q11EdgeS001G033082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((167667916689653322655771859724186576907774862202874987961878583493809506153806572361612219775080895075424211749642802784148503213044032012346836054278786165 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (167667916693086407700913067489386382748010047169731570074582285288009963313140675632489571883438297136276140359039638822048009104848852668217772109250022517 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G033082F00AtanDown * q11EdgeS001G033082F00AtanH0) + ((q11EdgeS001G033082F00AtanDown * q11EdgeS001G033082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G033082F00AtanUp - q11EdgeS001G033082F00AtanDown)) = N3.frac (167667916693086407700913067489386382748010047169731570074582285288009963313140675632489571883438297136276140359039638822048009104848852668217772109250022517) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G033082F00AtanSeries.lo = N3.frac (167667916689653321121019233984171560535365955105684079269421291607590327817868481147640588775471257117638041142074677789465837120980790215678717692462379915) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8c1d4410c0ebd30d
  have hBridge52 : q11EdgeS001G033082F00AtanSeries.hi = N3.frac (167667916693086407700913067489386382748010047169731570074582285288009963313140675632489571883438297136276140359039638822048009104848852668217772109250022517) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7348217c2c5be4a8
  have hInt53 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (167667916689653321121019233984171560535365955105684079269421291607590327817868481147640588775471257117638041142074677789465837120980790215678717692462379915 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (167667916689653321121019233984171560535365955105684079269421291607590327817868481147640588775471257117638041142074677789465837120980790215678717692462379915 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G033082F00AtanDown * q11EdgeS001G033082F00AtanH0) - ((q11EdgeS001G033082F00AtanDown * q11EdgeS001G033082F00AtanP6) / (13 : Rat))) = q11EdgeS001G033082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (167667916693086407700913067489386382748010047169731570074582285288009963313140675632489571883438297136276140359039638822048009104848852668217772109250022517 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (167667916693086407700913067489386382748010047169731570074582285288009963313140675632489571883438297136276140359039638822048009104848852668217772109250022517 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G033082F00AtanDown * q11EdgeS001G033082F00AtanH0) + ((q11EdgeS001G033082F00AtanDown * q11EdgeS001G033082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G033082F00AtanUp - q11EdgeS001G033082F00AtanDown)) = q11EdgeS001G033082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c24e63d59672d071 : q11EdgeS001G033082F00AtanShifted.lo = N3.frac (167667916689653321121019233984171560535365955105684079269421291607590327817868481147640588775471257117638041142074677789465837120980790215678717692462379915) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G033082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ab115639c2f8aaab : q11EdgeS001G033082F00AtanShifted.hi = N3.frac (167667916693086407700913067489386382748010047169731570074582285288009963313140675632489571883438297136276140359039638822048009104848852668217772109250022517) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G033082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F00AtanShifted_exact : atanS q11EdgeS001G033082F00AtanReduced = q11EdgeS001G033082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G033082F00AtanReduced q11EdgeS001G033082F00AtanRatio q11EdgeS001G033082F00AtanIndex q11EdgeS001G033082F00AtanSeries q11EdgeS001G033082F00AtanShifted
    q11EdgeS001G033082F00AtanIndex_exact q11EdgeS001G033082F00AtanRatio_exact q11EdgeS001G033082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082F00AtanSeries.lo = N3.frac (167667916689653321121019233984171560535365955105684079269421291607590327817868481147640588775471257117638041142074677789465837120980790215678717692462379915) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8c1d4410c0ebd30d
  have hBridge5 : q11EdgeS001G033082F00AtanSeries.hi = N3.frac (167667916693086407700913067489386382748010047169731570074582285288009963313140675632489571883438297136276140359039638822048009104848852668217772109250022517) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7348217c2c5be4a8
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (167667916689653321121019233984171560535365955105684079269421291607590327817868481147640588775471257117638041142074677789465837120980790215678717692462379915 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (167667916689653321121019233984171560535365955105684079269421291607590327817868481147640588775471257117638041142074677789465837120980790215678717692462379915 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G033082F00AtanSeries.lo) = N3.frac (167667916689653321121019233984171560535365955105684079269421291607590327817868481147640588775471257117638041142074677789465837120980790215678717692462379915) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (167667916693086407700913067489386382748010047169731570074582285288009963313140675632489571883438297136276140359039638822048009104848852668217772109250022517 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (167667916693086407700913067489386382748010047169731570074582285288009963313140675632489571883438297136276140359039638822048009104848852668217772109250022517 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G033082F00AtanSeries.hi) = N3.frac (167667916693086407700913067489386382748010047169731570074582285288009963313140675632489571883438297136276140359039638822048009104848852668217772109250022517) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G033082F00AtanShifted.lo = N3.frac (167667916689653321121019233984171560535365955105684079269421291607590327817868481147640588775471257117638041142074677789465837120980790215678717692462379915) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c24e63d59672d071
  have hBridge17 : q11EdgeS001G033082F00AtanShifted.hi = N3.frac (167667916693086407700913067489386382748010047169731570074582285288009963313140675632489571883438297136276140359039638822048009104848852668217772109250022517) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ab115639c2f8aaab
  have hInt18 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (167667916689653321121019233984171560535365955105684079269421291607590327817868481147640588775471257117638041142074677789465837120980790215678717692462379915 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (167667916689653321121019233984171560535365955105684079269421291607590327817868481147640588775471257117638041142074677789465837120980790215678717692462379915 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G033082F00AtanSeries.lo) = q11EdgeS001G033082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (167667916693086407700913067489386382748010047169731570074582285288009963313140675632489571883438297136276140359039638822048009104848852668217772109250022517 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (167667916693086407700913067489386382748010047169731570074582285288009963313140675632489571883438297136276140359039638822048009104848852668217772109250022517 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G033082F00AtanSeries.hi) = q11EdgeS001G033082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G033082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_deb4775243f9e29a : q11EdgeS001G033082F00AtanPositive.lo = N3.frac (549473148898391800534455003857055246565430140800174868463963507684724810424627585166484217713139807209426224431649279913613383298191315055465773917892017668126310296194971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G033082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d7f655154a5099a0 : q11EdgeS001G033082F00AtanPositive.hi = N3.frac (549473148898719205185979301393580789889051064861990911258481560713195126046564705272548341582647144434405802696314308121937478870829195686680026285473351473768548864618597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G033082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082F00AtanPositive_exact : atanP q11EdgeS001G033082F00AtanMagnitude = q11EdgeS001G033082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G033082F00AtanMagnitude q11EdgeS001G033082F00AtanReduced q11EdgeS001G033082F00AtanShifted q11EdgeS001G033082F00AtanPositive
    q11EdgeS001G033082F00AtanReduced_exact q11EdgeS001G033082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082F00AtanMagnitude = N3.frac (14537570127693019190829) (646164594050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (646164594050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 646164594049999999999 rfl
  have hInt7 : (1 : Int) * 646164594050000000000 < (14537570127693019190829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13891405533643019190828 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G033082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G033082F00AtanShifted.lo = N3.frac (167667916689653321121019233984171560535365955105684079269421291607590327817868481147640588775471257117638041142074677789465837120980790215678717692462379915) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c24e63d59672d071
  have hBridge24 : q11EdgeS001G033082F00AtanShifted.hi = N3.frac (167667916693086407700913067489386382748010047169731570074582285288009963313140675632489571883438297136276140359039638822048009104848852668217772109250022517) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ab115639c2f8aaab
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (167667916693086407700913067489386382748010047169731570074582285288009963313140675632489571883438297136276140359039638822048009104848852668217772109250022517 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (549473148898391800534455003857055246565430140800174868463963507684724810424627585166484217713139807209426224431649279913613383298191315055465773917892017668126310296194971 : Int) * 100000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G033082F00AtanShifted.hi) = N3.frac (549473148898391800534455003857055246565430140800174868463963507684724810424627585166484217713139807209426224431649279913613383298191315055465773917892017668126310296194971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (167667916689653321121019233984171560535365955105684079269421291607590327817868481147640588775471257117638041142074677789465837120980790215678717692462379915 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (549473148898719205185979301393580789889051064861990911258481560713195126046564705272548341582647144434405802696314308121937478870829195686680026285473351473768548864618597 : Int) * 200000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G033082F00AtanShifted.lo) = N3.frac (549473148898719205185979301393580789889051064861990911258481560713195126046564705272548341582647144434405802696314308121937478870829195686680026285473351473768548864618597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G033082F00AtanPositive.lo = N3.frac (549473148898391800534455003857055246565430140800174868463963507684724810424627585166484217713139807209426224431649279913613383298191315055465773917892017668126310296194971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_deb4775243f9e29a
  have hBridge46 : q11EdgeS001G033082F00AtanPositive.hi = N3.frac (549473148898719205185979301393580789889051064861990911258481560713195126046564705272548341582647144434405802696314308121937478870829195686680026285473351473768548864618597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d7f655154a5099a0
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (549473148898391800534455003857055246565430140800174868463963507684724810424627585166484217713139807209426224431649279913613383298191315055465773917892017668126310296194971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (549473148898391800534455003857055246565430140800174868463963507684724810424627585166484217713139807209426224431649279913613383298191315055465773917892017668126310296194971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G033082F00AtanShifted.hi) = q11EdgeS001G033082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (549473148898719205185979301393580789889051064861990911258481560713195126046564705272548341582647144434405802696314308121937478870829195686680026285473351473768548864618597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (549473148898719205185979301393580789889051064861990911258481560713195126046564705272548341582647144434405802696314308121937478870829195686680026285473351473768548864618597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G033082F00AtanShifted.lo) = q11EdgeS001G033082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G033082F00AtanValue_exact : atanI q11EdgeS001G033082F00AtanArgument = q11EdgeS001G033082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G033082F00AtanArgument q11EdgeS001G033082F00AtanMagnitude q11EdgeS001G033082F00AtanPositive q11EdgeS001G033082F00AtanValue
    q11EdgeS001G033082F00AtanMagnitude_exact q11EdgeS001G033082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082F00AtanArgument = N3.frac (14537570127693019190829) (646164594050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (646164594050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 646164594049999999999 rfl
  have hInt7 : (0 : Int) * 646164594050000000000 ≤ (14537570127693019190829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14537570127693019190829 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G033082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G033082F00AtanPositive.lo = N3.frac (549473148898391800534455003857055246565430140800174868463963507684724810424627585166484217713139807209426224431649279913613383298191315055465773917892017668126310296194971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_deb4775243f9e29a
  have hBridge10 : q11EdgeS001G033082F00AtanPositive.hi = N3.frac (549473148898719205185979301393580789889051064861990911258481560713195126046564705272548341582647144434405802696314308121937478870829195686680026285473351473768548864618597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d7f655154a5099a0
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1678269978760 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (549473148898391800534455003857055246565430140800174868463963507684724810424627585166484217713139807209426224431649279913613383298191315055465773917892017668126310296194971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 250862273250374356464072864023957937156688961183664031635298949441802519424026602161979790128449937432059082776190633505449991534623445252363482691759185742201263275114496 rfl
  have hInt13 : (549473148898391800534455003857055246565430140800174868463963507684724810424627585166484217713139807209426224431649279913613383298191315055465773917892017668126310296194971 : Int) * 1099511627776 < ((1678269978760 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 109122785179024350896142296849086994023971783357375649620254907188789147712322434275317332207537251920630591751460595495063170870428819225388430211716014257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G033082F00AtanPositive.lo) = N3.frac (1678269978760) 1099511627776 := root129_rdn_cert (1678269978760 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1678269978762 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (549473148898719205185979301393580789889051064861990911258481560713195126046564705272548341582647144434405802696314308121937478870829195686680026285473351473768548864618597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 250862436159890073104004658308164371556671076314044725131428293583775594423860170121990831205117574219203916963922560539007808154736156864825794503198527210190240871350271 rfl
  have hInt17 : (549473148898719205185979301393580789889051064861990911258481560713195126046564705272548341582647144434405802696314308121937478870829195686680026285473351473768548864618597 : Int) * 1099511627776 ≤ (1678269978762 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 109122622269508634256210502564880559623989668226994956124125563046816072712488866315306291130869615133485757563728668461505354250316107612926118400276672789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G033082F00AtanPositive.hi) = N3.frac (1678269978762) 1099511627776 := root129_rup_cert (1678269978762 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G033082F00AtanValue.lo = N3.frac (209783747345) (137438953472) := rfl
  have hBridge20 : q11EdgeS001G033082F00AtanValue.hi = N3.frac (839134989381) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1678269978760 : Int) * 137438953472 = (209783747345 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G033082F00AtanPositive.lo) = q11EdgeS001G033082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1678269978762 : Int) * 549755813888 = (839134989381 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G033082F00AtanPositive.hi) = q11EdgeS001G033082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G033082F00 : EV := ⟨⟨((211835450555 : Rat) / 549755813888), ((211835450557 : Rat) / 549755813888)⟩, ⟨((2342191926289 : Rat) / 2199023255552), ((2342191926291 : Rat) / 2199023255552)⟩, ⟨((209783747345 : Rat) / 137438953472), ((839134989381 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G033082F00AtU_exact : edge q11EdgeS001G033082F00U q11EdgeS001G033082Y = q11EdgeS001G033082F00 := by
  refine q11Edge082_exact q11EdgeS001G033082F00U q11EdgeS001G033082Y q11EdgeS001G033082F00LogArgument q11EdgeS001G033082F00AtanArgument q11EdgeS001G033082F00LogValue q11EdgeS001G033082F00AtanValue q11EdgeS001G033082F00
    q11EdgeS001G033082F00LogArgument_exact q11EdgeS001G033082F00AtanArgument_exact q11EdgeS001G033082F00LogValue_exact q11EdgeS001G033082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082F00U = N3.frac (14537570127693019190829) (5015923749837104605000) := rfl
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
  have hInt18 : (0 : Int) * 5015923749837104605000 ≤ (14537570127693019190829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14537570127693019190829 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G033082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003184749967420921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003184749967420920 rfl
  have hInt22 : (0 : Int) * 1003184749967420921 ≤ (129232918810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129232918810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G033082F00LogValue.lo = N3.frac (2342191926289) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G033082F00LogValue.hi = N3.frac (2342191926291) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2342191926289 : Int) * (2199023255552 : Int) = (2342191926289 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F00LogValue.lo) = N3.frac (2342191926289) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2342191926291 : Int) * (2199023255552 : Int) = (2342191926291 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F00LogValue.hi) = N3.frac (2342191926291) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G033082F00AtanValue.lo = N3.frac (209783747345) (137438953472) := rfl
  have hBridge37 : q11EdgeS001G033082F00AtanValue.hi = N3.frac (839134989381) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2342191926289 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (143168670737 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F00LogValue.lo) - (1 : Rat)) = N3.frac (143168670737) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11030132973967385398172671016960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14537570127693019190829 : Int) * (143168670737 : Int) * (11030132973967385398172671016960000 : Int) = (2081324590927728909945219271070973 : Int) * 5015923749837104605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G033082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F00LogValue.lo) - (1 : Rat))) = N3.frac (2081324590927728909945219271070973) (11030132973967385398172671016960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003184749967420921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1077161423239002480290299904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (129232918810000000 : Int) * (209783747345 : Int) * (1077161423239002480290299904 : Int) = (211804421783546391089453125 : Int) * 1003184749967420921 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS001G033082Y * q11EdgeS001G033082F00AtanValue.lo) = N3.frac (211804421783546391089453125) (1077161423239002480290299904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11030132973967385398172671016960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1077161423239002480290299904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11030132973967385398172671016960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((2081324590927728909945219271070973 : Int) * 1077161423239002480290299904 + (211804421783546391089453125 : Int) * 11030132973967385398172671016960000) * (11030132973967385398172671016960000 : Int) = (4250201869991243954701219271070973 : Int) * 11030132973967385398172671016960000 * 1077161423239002480290299904 := rfl
  have hBridge57 : ((q11EdgeS001G033082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082F00AtanValue.lo)) = N3.frac (4250201869991243954701219271070973) (11030132973967385398172671016960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2342191926291 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (143168670739 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F00LogValue.hi) - (1 : Rat)) = N3.frac (143168670739) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11030132973967385398172671016960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14537570127693019190829 : Int) * (143168670739 : Int) * (11030132973967385398172671016960000 : Int) = (2081324590956804050200605309452631 : Int) * 5015923749837104605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G033082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F00LogValue.hi) - (1 : Rat))) = N3.frac (2081324590956804050200605309452631) (11030132973967385398172671016960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003184749967420921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4308645692956009921161199616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (129232918810000000 : Int) * (839134989381 : Int) * (4308645692956009921161199616 : Int) = (847217687135195196536015625 : Int) * 1003184749967420921 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G033082Y * q11EdgeS001G033082F00AtanValue.hi) = N3.frac (847217687135195196536015625) (4308645692956009921161199616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11030132973967385398172671016960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4308645692956009921161199616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11030132973967385398172671016960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((2081324590956804050200605309452631 : Int) * 4308645692956009921161199616 + (847217687135195196536015625 : Int) * 11030132973967385398172671016960000) * (11030132973967385398172671016960000 : Int) = (4250201870022903753332805309452631 : Int) * 11030132973967385398172671016960000 * 4308645692956009921161199616 := rfl
  have hBridge77 : ((q11EdgeS001G033082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082F00AtanValue.hi)) = N3.frac (4250201870022903753332805309452631) (11030132973967385398172671016960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11030132973967385398172671016960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (423670901110 : Int) * 11030132973967385398172671016960000 ≤ (4250201869991243954701219271070973 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6785424106185531336122417228546048 rfl
  have hInt80 : (4250201869991243954701219271070973 : Int) * 1099511627776 < ((423670901110 : Int)+1) * 11030132973967385398172671016960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4244708867781854062050253788413951 rfl
  have hBridge81 : (rdn ((q11EdgeS001G033082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082F00AtanValue.lo))) = N3.frac (423670901110) 1099511627776 := root129_rdn_cert (423670901110 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11030132973967385398172671016960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((423670901114 : Int)-1) * 11030132973967385398172671016960000 < (4250201870022903753332805309452631 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8505341912758917531216404499398655 rfl
  have hInt84 : (4250201870022903753332805309452631 : Int) * 1099511627776 ≤ (423670901114 : Int) * 11030132973967385398172671016960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2524791061208467866956266517561344 rfl
  have hBridge85 : (rup ((q11EdgeS001G033082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082F00AtanValue.hi))) = N3.frac (423670901114) 1099511627776 := root129_rup_cert (423670901114 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G033082F00.g.lo = N3.frac (211835450555) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (423670901110 : Int) * 549755813888 = (211835450555 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G033082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082F00AtanValue.lo))) = q11EdgeS001G033082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G033082F00.g.hi = N3.frac (211835450557) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (423670901114 : Int) * 549755813888 = (211835450557 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G033082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082F00AtanValue.hi))) = q11EdgeS001G033082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G033082F00.l.lo = N3.frac (2342191926289) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2342191926289 : Int) * 2199023255552 = (2342191926289 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F00LogValue.lo) = q11EdgeS001G033082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G033082F00.l.hi = N3.frac (2342191926291) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2342191926291 : Int) * 2199023255552 = (2342191926291 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082F00LogValue.hi) = q11EdgeS001G033082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G033082F00.a.lo = N3.frac (209783747345) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (209783747345 : Int) * 137438953472 = (209783747345 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS001G033082F00AtanValue.lo = q11EdgeS001G033082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G033082F00.a.hi = N3.frac (839134989381) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (839134989381 : Int) * 549755813888 = (839134989381 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G033082F00AtanValue.hi = q11EdgeS001G033082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G033082F00_exact : edge (q11EdgeS001G033082X + frequencyEdge 0) q11EdgeS001G033082Y = q11EdgeS001G033082F00 := by
  rw [q11EdgeS001G033082F00U_exact]
  exact q11EdgeS001G033082F00AtU_exact

end Li2Lean.P0.Q11Data
end
