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
def q11EdgeS001G033082E2U : Rat := ((1997760753100257678329 : Rat) / 5015923749837104605000)
def q11EdgeS001G033082E2LogArgument : Rat := ((4408576709231510014317701245537921236232241 : Rat) / 25159491064179920738934272409712206025000000)
def q11EdgeS001G033082E2AtanArgument : Rat := ((1997760753100257678329 : Rat) / 646164594050000000000)
theorem q11EdgeS001G033082E2U_exact : q11EdgeS001G033082X - 2 = q11EdgeS001G033082E2U := by
  have hBridge1 : q11EdgeS001G033082X = N3.frac (12029608252774466888329) (5015923749837104605000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029608252774466888329 : Int) * 1 - (2 : Int) * 5015923749837104605000) * (5015923749837104605000 : Int) = (1997760753100257678329 : Int) * 5015923749837104605000 * 1 := rfl
  have hBridge7 : (q11EdgeS001G033082X - (2 : Rat)) = N3.frac (1997760753100257678329) (5015923749837104605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G033082E2U = N3.frac (1997760753100257678329) (5015923749837104605000) := rfl
  have hInt9 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1997760753100257678329 : Int) * 5015923749837104605000 = (1997760753100257678329 : Int) * 5015923749837104605000 := rfl
  have hBridge12 : (q11EdgeS001G033082X - (2 : Rat)) = q11EdgeS001G033082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G033082E2LogArgument_exact : q11EdgeS001G033082E2U ^ 2 + q11EdgeS001G033082Y ^ 2 = q11EdgeS001G033082E2LogArgument := by
  have hBridge1 : q11EdgeS001G033082E2U = N3.frac (1997760753100257678329) (5015923749837104605000) := rfl
  have hInt2 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1997760753100257678329 : Int) * (1997760753100257678329 : Int) * (25159491064179920738934272409712206025000000 : Int) = (3991048026627708718915201245537921236232241 : Int) * 5015923749837104605000 * 5015923749837104605000 := rfl
  have hBridge6 : (q11EdgeS001G033082E2U * q11EdgeS001G033082E2U) = N3.frac (3991048026627708718915201245537921236232241) (25159491064179920738934272409712206025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082E2U ^ 2) = (q11EdgeS001G033082E2U * q11EdgeS001G033082E2U) := pow_two q11EdgeS001G033082E2U
  have hBridge8 : (q11EdgeS001G033082E2U ^ 2) = N3.frac (3991048026627708718915201245537921236232241) (25159491064179920738934272409712206025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3991048026627708718915201245537921236232241 : Int) * 1006379642567196829557370896388488241 + (16701147304152051816100000000000000 : Int) * 25159491064179920738934272409712206025000000) * (25159491064179920738934272409712206025000000 : Int) = (4408576709231510014317701245537921236232241 : Int) * 25159491064179920738934272409712206025000000 * 1006379642567196829557370896388488241 := rfl
  have hBridge21 : ((q11EdgeS001G033082E2U ^ 2) + (q11EdgeS001G033082Y ^ 2)) = N3.frac (4408576709231510014317701245537921236232241) (25159491064179920738934272409712206025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G033082E2LogArgument = N3.frac (4408576709231510014317701245537921236232241) (25159491064179920738934272409712206025000000) := rfl
  have hInt23 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4408576709231510014317701245537921236232241 : Int) * 25159491064179920738934272409712206025000000 = (4408576709231510014317701245537921236232241 : Int) * 25159491064179920738934272409712206025000000 := rfl
  have hBridge26 : ((q11EdgeS001G033082E2U ^ 2) + (q11EdgeS001G033082Y ^ 2)) = q11EdgeS001G033082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G033082E2AtanArgument_exact : q11EdgeS001G033082E2U / q11EdgeS001G033082Y = q11EdgeS001G033082E2AtanArgument := by
  have hBridge1 : q11EdgeS001G033082E2U = N3.frac (1997760753100257678329) (5015923749837104605000) := rfl
  have hBridge2 : q11EdgeS001G033082Y = N3.frac (129232918810000000) (1003184749967420921) := rfl
  have hInt3 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003184749967420921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (129232918810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1997760753100257678329 : Int) * 1003184749967420921 * (646164594050000000000 : Int) = (1997760753100257678329 : Int) * 5015923749837104605000 * (129232918810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G033082E2U / q11EdgeS001G033082Y) = N3.frac (1997760753100257678329) (646164594050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G033082E2AtanArgument = N3.frac (1997760753100257678329) (646164594050000000000) := rfl
  have hInt10 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1997760753100257678329 : Int) * 646164594050000000000 = (1997760753100257678329 : Int) * 646164594050000000000 := rfl
  have hBridge13 : (q11EdgeS001G033082E2U / q11EdgeS001G033082Y) = q11EdgeS001G033082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G033082E2LogK : Int := -2
def q11EdgeS001G033082E2LogDown : Rat := ((770648554277 : Rat) / 1099511627776)
def q11EdgeS001G033082E2LogUp : Rat := ((385324277139 : Rat) / 549755813888)
def q11EdgeS001G033082E2LogY : Rat := ((-328863073499 : Rat) / 1870160182053)
theorem q11EdgeS001G033082E2LogK_exact : logRed q11EdgeS001G033082E2LogArgument = q11EdgeS001G033082E2LogK := by
  have hBridge1 : q11EdgeS001G033082E2LogArgument = N3.frac (4408576709231510014317701245537921236232241) (25159491064179920738934272409712206025000000) := rfl
  have hInt2 : (25159491064179920738934272409712206025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9287483529320576613038237026012640765878639 : Int) * 4408576709231510014317701245537921236232241 + (1627401105622028844950125789845463086346089 : Int) * 25159491064179920738934272409712206025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G033082E2LogArgument.num = (4408576709231510014317701245537921236232241 : Int) ∧ q11EdgeS001G033082E2LogArgument.den = (25159491064179920738934272409712206025000000 : Nat) := N3.canonical hInt2 (-9287483529320576613038237026012640765878639) (1627401105622028844950125789845463086346089) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4408576709231510014317701245537921236232241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4408576709231510014317701245537921236232241 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4408576709231510014317701245537921236232241 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25159491064179920738934272409712206025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25159491064179920738934272409712206025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25159491064179920738934272409712206025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3144936383022490092366784051214025753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4408576709231510014317701245537921236232241 : Int) * 8 * (3144936383022490092366784051214025753125000 : Int) = (4408576709231510014317701245537921236232241 : Int) * 25159491064179920738934272409712206025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G033082E2LogArgument / pow2z (-3 : Int)) = N3.frac (4408576709231510014317701245537921236232241) (3144936383022490092366784051214025753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : 0 < (3144936383022490092366784051214025753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3144936383022490092366784051214025753124999 rfl
  have hInt42 : (4 : Int) * 3144936383022490092366784051214025753125000 < (4408576709231510014317701245537921236232241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 645984595604569673485967531757660696196722 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G033082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (141 : Int) - 144 = -3 := rfl
  have he : (Nat.log2 q11EdgeS001G033082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G033082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4408576709231510014317701245537921236232241 : Int) - (Nat.log2 25159491064179920738934272409712206025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS001G033082E2LogArgument (-3) he hBridge43
theorem q11EdgeS001G033082E2LogDown_exact : rdn (q11EdgeS001G033082E2LogArgument / pow2z q11EdgeS001G033082E2LogK) = q11EdgeS001G033082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS001G033082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G033082E2LogK]
  have hBridge9 : pow2z q11EdgeS001G033082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS001G033082E2LogArgument = N3.frac (4408576709231510014317701245537921236232241) (25159491064179920738934272409712206025000000) := rfl
  have hInt11 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6289872766044980184733568102428051506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4408576709231510014317701245537921236232241 : Int) * 4 * (6289872766044980184733568102428051506250000 : Int) = (4408576709231510014317701245537921236232241 : Int) * 25159491064179920738934272409712206025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS001G033082E2LogArgument / pow2z q11EdgeS001G033082E2LogK) = N3.frac (4408576709231510014317701245537921236232241) (6289872766044980184733568102428051506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (6289872766044980184733568102428051506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (770648554277 : Int) * 6289872766044980184733568102428051506250000 ≤ (4408576709231510014317701245537921236232241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3659987354864117923962288483334801351076016 rfl
  have hInt19 : (4408576709231510014317701245537921236232241 : Int) * 1099511627776 < ((770648554277 : Int)+1) * 6289872766044980184733568102428051506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2629885411180862260771279619093250155173983 rfl
  have hBridge20 : (rdn (q11EdgeS001G033082E2LogArgument / pow2z q11EdgeS001G033082E2LogK)) = N3.frac (770648554277) 1099511627776 := root129_rdn_cert (770648554277 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS001G033082E2LogDown = N3.frac (770648554277) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (770648554277 : Int) * 1099511627776 = (770648554277 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS001G033082E2LogArgument / pow2z q11EdgeS001G033082E2LogK)) = q11EdgeS001G033082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS001G033082E2LogUp_exact : rup (q11EdgeS001G033082E2LogArgument / pow2z q11EdgeS001G033082E2LogK) = q11EdgeS001G033082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS001G033082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G033082E2LogK]
  have hBridge16 : pow2z q11EdgeS001G033082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS001G033082E2LogArgument = N3.frac (4408576709231510014317701245537921236232241) (25159491064179920738934272409712206025000000) := rfl
  have hInt18 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6289872766044980184733568102428051506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4408576709231510014317701245537921236232241 : Int) * 4 * (6289872766044980184733568102428051506250000 : Int) = (4408576709231510014317701245537921236232241 : Int) * 25159491064179920738934272409712206025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G033082E2LogArgument / pow2z q11EdgeS001G033082E2LogK) = N3.frac (4408576709231510014317701245537921236232241) (6289872766044980184733568102428051506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (6289872766044980184733568102428051506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((770648554278 : Int)-1) * 6289872766044980184733568102428051506250000 < (4408576709231510014317701245537921236232241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3659987354864117923962288483334801351076015 rfl
  have hInt26 : (4408576709231510014317701245537921236232241 : Int) * 1099511627776 ≤ (770648554278 : Int) * 6289872766044980184733568102428051506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2629885411180862260771279619093250155173984 rfl
  have hBridge27 : (rup (q11EdgeS001G033082E2LogArgument / pow2z q11EdgeS001G033082E2LogK)) = N3.frac (770648554278) 1099511627776 := root129_rup_cert (770648554278 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS001G033082E2LogUp = N3.frac (385324277139) (549755813888) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (770648554278 : Int) * 549755813888 = (385324277139 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS001G033082E2LogArgument / pow2z q11EdgeS001G033082E2LogK)) = q11EdgeS001G033082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS001G033082E2LogY_exact : logCoordinate q11EdgeS001G033082E2LogDown = q11EdgeS001G033082E2LogY := by
  have hBridge1 : q11EdgeS001G033082E2LogDown = N3.frac (770648554277) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((770648554277 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-328863073499 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G033082E2LogDown - (1 : Rat)) = N3.frac (-328863073499) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((770648554277 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1870160182053 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G033082E2LogDown + (1 : Rat)) = N3.frac (1870160182053) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1870160182053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1870160182053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-328863073499 : Int) * 1099511627776 * (1870160182053 : Int) = (-328863073499 : Int) * 1099511627776 * (1870160182053 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G033082E2LogDown - (1 : Rat)) / (q11EdgeS001G033082E2LogDown + (1 : Rat))) = N3.frac (-328863073499) (1870160182053) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G033082E2LogDown = ((q11EdgeS001G033082E2LogDown - (1 : Rat)) / (q11EdgeS001G033082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G033082E2LogDown = N3.frac (-328863073499) (1870160182053) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G033082E2LogY = N3.frac (-328863073499) (1870160182053) := rfl
  have hInt23 : (1870160182053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1870160182053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-328863073499 : Int) * 1870160182053 = (-328863073499 : Int) * 1870160182053 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G033082E2LogDown = q11EdgeS001G033082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G033082E2LogH0 : Rat := ((67868015666026916903183149547485109341571574082017915575719807199470533056093037358020944525895180875199702085817551591747556 : Rat) / 67162605517821778172235169619746645934455360091017287669651570400785845334981297366937965395411755213681374543433678205207955)
def q11EdgeS001G033082E2LogH1 : Rat := ((6522460844136357336595527239808707068046857256664123719091888999175711282054272928876522837540636601 : Rat) / 19203037219452302753512913368631104161534736629898595403817926788629288595438794469602749486105697995)
def q11EdgeS001G033082E2LogH2 : Rat := ((1122953335990308070857379238707589270512748018788882686223526571371187995936 : Rat) / 5490505253757909384488793606095989490683426389457827700001733548604782031555)
def q11EdgeS001G033082E2LogH3 : Rat := ((45958527182900752442690032392391644007433325042925 : Rat) / 313967500005741285538577495440352141990270869559679)
def q11EdgeS001G033082E2LogH4 : Rat := ((1460957350440832934117404 : Rat) / 12824163390633870378747633)
def q11EdgeS001G033082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G033082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G033082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G033082E2LogP1 : Rat := ((108150921111208676103001 : Rat) / 3497499106536510103294809)
def q11EdgeS001G033082E2LogP2 : Rat := ((11696621737202882499827867668424185683961206001 : Rat) / 12232500000223686449554967354818914622997566346481)
def q11EdgeS001G033082E2LogP3 : Rat := ((1265000414767877524483082471549259792068850251285716625368152855309001 : Rat) / 42783157821490202996016573553994723304026699138632423636377144534582717129)
def q11EdgeS001G033082E2LogP4 : Rat := ((136810960063206976884128232766436082339597477995689132309213183721508587473999684342358412001 : Rat) / 149634056255472488988412311963359253206764181531677366782996832119189261782639956905995450541083361)
def q11EdgeS001G033082E2LogP5 : Rat := ((14796231348944618508653968566509328198876568073300314506832864547553758325117119287448136908546654124040979470515001 : Rat) / 523344978060948920822611711322701137151600208501433410412869379746383210402451667794321808275935754911802918520262427573049)
def q11EdgeS001G033082E2LogP6 : Rat := ((1600226049362902169334424817618180637236759749412179660171719408692668774011918267227216788529972542976132210560040720555420225791191618001 : Rat) / 1830398593178538332327048500361725849062447105037933306657993367094098690859670387382991019937778454021510578637943167022928936404480605024430002641)
theorem q11EdgeS001G033082E2LogH6_exact : hsum (q11EdgeS001G033082E2LogY ^ 2) 6 0 = q11EdgeS001G033082E2LogH6 := by
  have hBridge1 : q11EdgeS001G033082E2LogY = N3.frac (-328863073499) (1870160182053) := rfl
  have hInt2 : (1870160182053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1870160182053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3497499106536510103294809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-328863073499 : Int) * (-328863073499 : Int) * (3497499106536510103294809 : Int) = (108150921111208676103001 : Int) * 1870160182053 * 1870160182053 := rfl
  have hBridge6 : (q11EdgeS001G033082E2LogY * q11EdgeS001G033082E2LogY) = N3.frac (108150921111208676103001) (3497499106536510103294809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082E2LogY ^ 2) = (q11EdgeS001G033082E2LogY * q11EdgeS001G033082E2LogY) := pow_two q11EdgeS001G033082E2LogY
  have hBridge8 : (q11EdgeS001G033082E2LogY ^ 2) = N3.frac (108150921111208676103001) (3497499106536510103294809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G033082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G033082E2LogH5_exact : hsum (q11EdgeS001G033082E2LogY ^ 2) 5 1 = q11EdgeS001G033082E2LogH5 := by
  have hBridge1 : q11EdgeS001G033082E2LogY = N3.frac (-328863073499) (1870160182053) := rfl
  have hInt2 : (1870160182053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1870160182053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3497499106536510103294809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-328863073499 : Int) * (-328863073499 : Int) * (3497499106536510103294809 : Int) = (108150921111208676103001 : Int) * 1870160182053 * 1870160182053 := rfl
  have hBridge6 : (q11EdgeS001G033082E2LogY * q11EdgeS001G033082E2LogY) = N3.frac (108150921111208676103001) (3497499106536510103294809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082E2LogY ^ 2) = (q11EdgeS001G033082E2LogY * q11EdgeS001G033082E2LogY) := pow_two q11EdgeS001G033082E2LogY
  have hBridge8 : (q11EdgeS001G033082E2LogY ^ 2) = N3.frac (108150921111208676103001) (3497499106536510103294809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3497499106536510103294809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (108150921111208676103001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3497499106536510103294809 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G033082E2LogY ^ 2) * q11EdgeS001G033082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G033082E2LogY ^ 2) * q11EdgeS001G033082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G033082E2LogY ^ 2) * q11EdgeS001G033082E2LogH6)) = q11EdgeS001G033082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082E2LogY ^ 2) 5 0 q11EdgeS001G033082E2LogH6 q11EdgeS001G033082E2LogH5 q11EdgeS001G033082E2LogH6_exact hBridge32
theorem q11EdgeS001G033082E2LogH4_exact : hsum (q11EdgeS001G033082E2LogY ^ 2) 4 2 = q11EdgeS001G033082E2LogH4 := by
  have hBridge1 : q11EdgeS001G033082E2LogY = N3.frac (-328863073499) (1870160182053) := rfl
  have hInt2 : (1870160182053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1870160182053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3497499106536510103294809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-328863073499 : Int) * (-328863073499 : Int) * (3497499106536510103294809 : Int) = (108150921111208676103001 : Int) * 1870160182053 * 1870160182053 := rfl
  have hBridge6 : (q11EdgeS001G033082E2LogY * q11EdgeS001G033082E2LogY) = N3.frac (108150921111208676103001) (3497499106536510103294809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082E2LogY ^ 2) = (q11EdgeS001G033082E2LogY * q11EdgeS001G033082E2LogY) := pow_two q11EdgeS001G033082E2LogY
  have hBridge8 : (q11EdgeS001G033082E2LogY ^ 2) = N3.frac (108150921111208676103001) (3497499106536510103294809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082E2LogH4 = N3.frac (1460957350440832934117404) (12824163390633870378747633) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3497499106536510103294809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38472490171901611136242899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (108150921111208676103001 : Int) * (1 : Int) * (38472490171901611136242899 : Int) = (108150921111208676103001 : Int) * 3497499106536510103294809 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G033082E2LogY ^ 2) * q11EdgeS001G033082E2LogH5) = N3.frac (108150921111208676103001) (38472490171901611136242899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38472490171901611136242899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12824163390633870378747633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38472490171901611136242899 + (108150921111208676103001 : Int) * 9) * (12824163390633870378747633 : Int) = (1460957350440832934117404 : Int) * 9 * 38472490171901611136242899 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G033082E2LogY ^ 2) * q11EdgeS001G033082E2LogH5)) = N3.frac (1460957350440832934117404) (12824163390633870378747633) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12824163390633870378747633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12824163390633870378747633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1460957350440832934117404 : Int) * 12824163390633870378747633 = (1460957350440832934117404 : Int) * 12824163390633870378747633 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G033082E2LogY ^ 2) * q11EdgeS001G033082E2LogH5)) = q11EdgeS001G033082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082E2LogY ^ 2) 4 1 q11EdgeS001G033082E2LogH5 q11EdgeS001G033082E2LogH4 q11EdgeS001G033082E2LogH5_exact hBridge32
theorem q11EdgeS001G033082E2LogH3_exact : hsum (q11EdgeS001G033082E2LogY ^ 2) 3 3 = q11EdgeS001G033082E2LogH3 := by
  have hBridge1 : q11EdgeS001G033082E2LogY = N3.frac (-328863073499) (1870160182053) := rfl
  have hInt2 : (1870160182053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1870160182053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3497499106536510103294809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-328863073499 : Int) * (-328863073499 : Int) * (3497499106536510103294809 : Int) = (108150921111208676103001 : Int) * 1870160182053 * 1870160182053 := rfl
  have hBridge6 : (q11EdgeS001G033082E2LogY * q11EdgeS001G033082E2LogY) = N3.frac (108150921111208676103001) (3497499106536510103294809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082E2LogY ^ 2) = (q11EdgeS001G033082E2LogY * q11EdgeS001G033082E2LogY) := pow_two q11EdgeS001G033082E2LogY
  have hBridge8 : (q11EdgeS001G033082E2LogY ^ 2) = N3.frac (108150921111208676103001) (3497499106536510103294809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082E2LogH3 = N3.frac (45958527182900752442690032392391644007433325042925) (313967500005741285538577495440352141990270869559679) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082E2LogH4 = N3.frac (1460957350440832934117404) (12824163390633870378747633) := rfl
  have hInt19 : (3497499106536510103294809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12824163390633870378747633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44852500000820183648368213634336020284324409937097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (108150921111208676103001 : Int) * (1460957350440832934117404 : Int) * (44852500000820183648368213634336020284324409937097 : Int) = (158003883154366970617402679722231960444130729404 : Int) * 3497499106536510103294809 * 12824163390633870378747633 := rfl
  have hBridge23 : ((q11EdgeS001G033082E2LogY ^ 2) * q11EdgeS001G033082E2LogH4) = N3.frac (158003883154366970617402679722231960444130729404) (44852500000820183648368213634336020284324409937097) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44852500000820183648368213634336020284324409937097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (313967500005741285538577495440352141990270869559679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44852500000820183648368213634336020284324409937097 + (158003883154366970617402679722231960444130729404 : Int) * 7) * (313967500005741285538577495440352141990270869559679 : Int) = (45958527182900752442690032392391644007433325042925 : Int) * 7 * 44852500000820183648368213634336020284324409937097 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G033082E2LogY ^ 2) * q11EdgeS001G033082E2LogH4)) = N3.frac (45958527182900752442690032392391644007433325042925) (313967500005741285538577495440352141990270869559679) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (313967500005741285538577495440352141990270869559679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (313967500005741285538577495440352141990270869559679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (45958527182900752442690032392391644007433325042925 : Int) * 313967500005741285538577495440352141990270869559679 = (45958527182900752442690032392391644007433325042925 : Int) * 313967500005741285538577495440352141990270869559679 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G033082E2LogY ^ 2) * q11EdgeS001G033082E2LogH4)) = q11EdgeS001G033082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082E2LogY ^ 2) 3 2 q11EdgeS001G033082E2LogH4 q11EdgeS001G033082E2LogH3 q11EdgeS001G033082E2LogH4_exact hBridge32
theorem q11EdgeS001G033082E2LogH2_exact : hsum (q11EdgeS001G033082E2LogY ^ 2) 2 4 = q11EdgeS001G033082E2LogH2 := by
  have hBridge1 : q11EdgeS001G033082E2LogY = N3.frac (-328863073499) (1870160182053) := rfl
  have hInt2 : (1870160182053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1870160182053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3497499106536510103294809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-328863073499 : Int) * (-328863073499 : Int) * (3497499106536510103294809 : Int) = (108150921111208676103001 : Int) * 1870160182053 * 1870160182053 := rfl
  have hBridge6 : (q11EdgeS001G033082E2LogY * q11EdgeS001G033082E2LogY) = N3.frac (108150921111208676103001) (3497499106536510103294809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082E2LogY ^ 2) = (q11EdgeS001G033082E2LogY * q11EdgeS001G033082E2LogY) := pow_two q11EdgeS001G033082E2LogY
  have hBridge8 : (q11EdgeS001G033082E2LogY ^ 2) = N3.frac (108150921111208676103001) (3497499106536510103294809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082E2LogH2 = N3.frac (1122953335990308070857379238707589270512748018788882686223526571371187995936) (5490505253757909384488793606095989490683426389457827700001733548604782031555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082E2LogH3 = N3.frac (45958527182900752442690032392391644007433325042925) (313967500005741285538577495440352141990270869559679) := rfl
  have hInt19 : (3497499106536510103294809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (313967500005741285538577495440352141990270869559679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1098101050751581876897758721219197898136685277891565540000346709720956406311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (108150921111208676103001 : Int) * (45958527182900752442690032392391644007433325042925 : Int) * (1098101050751581876897758721219197898136685277891565540000346709720956406311 : Int) = (4970457047745238791924103497678274475212548179463429244635972330046317925 : Int) * 3497499106536510103294809 * 313967500005741285538577495440352141990270869559679 := rfl
  have hBridge23 : ((q11EdgeS001G033082E2LogY ^ 2) * q11EdgeS001G033082E2LogH3) = N3.frac (4970457047745238791924103497678274475212548179463429244635972330046317925) (1098101050751581876897758721219197898136685277891565540000346709720956406311) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1098101050751581876897758721219197898136685277891565540000346709720956406311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5490505253757909384488793606095989490683426389457827700001733548604782031555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1098101050751581876897758721219197898136685277891565540000346709720956406311 + (4970457047745238791924103497678274475212548179463429244635972330046317925 : Int) * 5) * (5490505253757909384488793606095989490683426389457827700001733548604782031555 : Int) = (1122953335990308070857379238707589270512748018788882686223526571371187995936 : Int) * 5 * 1098101050751581876897758721219197898136685277891565540000346709720956406311 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G033082E2LogY ^ 2) * q11EdgeS001G033082E2LogH3)) = N3.frac (1122953335990308070857379238707589270512748018788882686223526571371187995936) (5490505253757909384488793606095989490683426389457827700001733548604782031555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5490505253757909384488793606095989490683426389457827700001733548604782031555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5490505253757909384488793606095989490683426389457827700001733548604782031555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1122953335990308070857379238707589270512748018788882686223526571371187995936 : Int) * 5490505253757909384488793606095989490683426389457827700001733548604782031555 = (1122953335990308070857379238707589270512748018788882686223526571371187995936 : Int) * 5490505253757909384488793606095989490683426389457827700001733548604782031555 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G033082E2LogY ^ 2) * q11EdgeS001G033082E2LogH3)) = q11EdgeS001G033082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082E2LogY ^ 2) 2 3 q11EdgeS001G033082E2LogH3 q11EdgeS001G033082E2LogH2 q11EdgeS001G033082E2LogH3_exact hBridge32
theorem q11EdgeS001G033082E2LogH1_exact : hsum (q11EdgeS001G033082E2LogY ^ 2) 1 5 = q11EdgeS001G033082E2LogH1 := by
  have hBridge1 : q11EdgeS001G033082E2LogY = N3.frac (-328863073499) (1870160182053) := rfl
  have hInt2 : (1870160182053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1870160182053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3497499106536510103294809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-328863073499 : Int) * (-328863073499 : Int) * (3497499106536510103294809 : Int) = (108150921111208676103001 : Int) * 1870160182053 * 1870160182053 := rfl
  have hBridge6 : (q11EdgeS001G033082E2LogY * q11EdgeS001G033082E2LogY) = N3.frac (108150921111208676103001) (3497499106536510103294809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082E2LogY ^ 2) = (q11EdgeS001G033082E2LogY * q11EdgeS001G033082E2LogY) := pow_two q11EdgeS001G033082E2LogY
  have hBridge8 : (q11EdgeS001G033082E2LogY ^ 2) = N3.frac (108150921111208676103001) (3497499106536510103294809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082E2LogH1 = N3.frac (6522460844136357336595527239808707068046857256664123719091888999175711282054272928876522837540636601) (19203037219452302753512913368631104161534736629898595403817926788629288595438794469602749486105697995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082E2LogH2 = N3.frac (1122953335990308070857379238707589270512748018788882686223526571371187995936) (5490505253757909384488793606095989490683426389457827700001733548604782031555) := rfl
  have hInt19 : (3497499106536510103294809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5490505253757909384488793606095989490683426389457827700001733548604782031555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19203037219452302753512913368631104161534736629898595403817926788629288595438794469602749486105697995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (108150921111208676103001 : Int) * (1122953335990308070857379238707589270512748018788882686223526571371187995936 : Int) * (19203037219452302753512913368631104161534736629898595403817926788629288595438794469602749486105697995 : Int) = (121448437652256418757889450265005680868611713364591917819246736299281750241341439008939675505403936 : Int) * 3497499106536510103294809 * 5490505253757909384488793606095989490683426389457827700001733548604782031555 := rfl
  have hBridge23 : ((q11EdgeS001G033082E2LogY ^ 2) * q11EdgeS001G033082E2LogH2) = N3.frac (121448437652256418757889450265005680868611713364591917819246736299281750241341439008939675505403936) (19203037219452302753512913368631104161534736629898595403817926788629288595438794469602749486105697995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19203037219452302753512913368631104161534736629898595403817926788629288595438794469602749486105697995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19203037219452302753512913368631104161534736629898595403817926788629288595438794469602749486105697995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19203037219452302753512913368631104161534736629898595403817926788629288595438794469602749486105697995 + (121448437652256418757889450265005680868611713364591917819246736299281750241341439008939675505403936 : Int) * 3) * (19203037219452302753512913368631104161534736629898595403817926788629288595438794469602749486105697995 : Int) = (6522460844136357336595527239808707068046857256664123719091888999175711282054272928876522837540636601 : Int) * 3 * 19203037219452302753512913368631104161534736629898595403817926788629288595438794469602749486105697995 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G033082E2LogY ^ 2) * q11EdgeS001G033082E2LogH2)) = N3.frac (6522460844136357336595527239808707068046857256664123719091888999175711282054272928876522837540636601) (19203037219452302753512913368631104161534736629898595403817926788629288595438794469602749486105697995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19203037219452302753512913368631104161534736629898595403817926788629288595438794469602749486105697995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19203037219452302753512913368631104161534736629898595403817926788629288595438794469602749486105697995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6522460844136357336595527239808707068046857256664123719091888999175711282054272928876522837540636601 : Int) * 19203037219452302753512913368631104161534736629898595403817926788629288595438794469602749486105697995 = (6522460844136357336595527239808707068046857256664123719091888999175711282054272928876522837540636601 : Int) * 19203037219452302753512913368631104161534736629898595403817926788629288595438794469602749486105697995 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G033082E2LogY ^ 2) * q11EdgeS001G033082E2LogH2)) = q11EdgeS001G033082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082E2LogY ^ 2) 1 4 q11EdgeS001G033082E2LogH2 q11EdgeS001G033082E2LogH1 q11EdgeS001G033082E2LogH2_exact hBridge32
theorem q11EdgeS001G033082E2LogH0_exact : hsum (q11EdgeS001G033082E2LogY ^ 2) 0 6 = q11EdgeS001G033082E2LogH0 := by
  have hBridge1 : q11EdgeS001G033082E2LogY = N3.frac (-328863073499) (1870160182053) := rfl
  have hInt2 : (1870160182053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1870160182053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3497499106536510103294809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-328863073499 : Int) * (-328863073499 : Int) * (3497499106536510103294809 : Int) = (108150921111208676103001 : Int) * 1870160182053 * 1870160182053 := rfl
  have hBridge6 : (q11EdgeS001G033082E2LogY * q11EdgeS001G033082E2LogY) = N3.frac (108150921111208676103001) (3497499106536510103294809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082E2LogY ^ 2) = (q11EdgeS001G033082E2LogY * q11EdgeS001G033082E2LogY) := pow_two q11EdgeS001G033082E2LogY
  have hBridge8 : (q11EdgeS001G033082E2LogY ^ 2) = N3.frac (108150921111208676103001) (3497499106536510103294809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082E2LogH0 = N3.frac (67868015666026916903183149547485109341571574082017915575719807199470533056093037358020944525895180875199702085817551591747556) (67162605517821778172235169619746645934455360091017287669651570400785845334981297366937965395411755213681374543433678205207955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082E2LogH1 = N3.frac (6522460844136357336595527239808707068046857256664123719091888999175711282054272928876522837540636601) (19203037219452302753512913368631104161534736629898595403817926788629288595438794469602749486105697995) := rfl
  have hInt19 : (3497499106536510103294809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19203037219452302753512913368631104161534736629898595403817926788629288595438794469602749486105697995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (67162605517821778172235169619746645934455360091017287669651570400785845334981297366937965395411755213681374543433678205207955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (108150921111208676103001 : Int) * (6522460844136357336595527239808707068046857256664123719091888999175711282054272928876522837540636601 : Int) * (67162605517821778172235169619746645934455360091017287669651570400785845334981297366937965395411755213681374543433678205207955 : Int) = (705410148205138730947979927738463407116213991000627906068236798684687721111739991082979130483425661518327542383873386539601 : Int) * 3497499106536510103294809 * 19203037219452302753512913368631104161534736629898595403817926788629288595438794469602749486105697995 := rfl
  have hBridge23 : ((q11EdgeS001G033082E2LogY ^ 2) * q11EdgeS001G033082E2LogH1) = N3.frac (705410148205138730947979927738463407116213991000627906068236798684687721111739991082979130483425661518327542383873386539601) (67162605517821778172235169619746645934455360091017287669651570400785845334981297366937965395411755213681374543433678205207955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (67162605517821778172235169619746645934455360091017287669651570400785845334981297366937965395411755213681374543433678205207955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (67162605517821778172235169619746645934455360091017287669651570400785845334981297366937965395411755213681374543433678205207955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 67162605517821778172235169619746645934455360091017287669651570400785845334981297366937965395411755213681374543433678205207955 + (705410148205138730947979927738463407116213991000627906068236798684687721111739991082979130483425661518327542383873386539601 : Int) * 1) * (67162605517821778172235169619746645934455360091017287669651570400785845334981297366937965395411755213681374543433678205207955 : Int) = (67868015666026916903183149547485109341571574082017915575719807199470533056093037358020944525895180875199702085817551591747556 : Int) * 1 * 67162605517821778172235169619746645934455360091017287669651570400785845334981297366937965395411755213681374543433678205207955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G033082E2LogY ^ 2) * q11EdgeS001G033082E2LogH1)) = N3.frac (67868015666026916903183149547485109341571574082017915575719807199470533056093037358020944525895180875199702085817551591747556) (67162605517821778172235169619746645934455360091017287669651570400785845334981297366937965395411755213681374543433678205207955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (67162605517821778172235169619746645934455360091017287669651570400785845334981297366937965395411755213681374543433678205207955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (67162605517821778172235169619746645934455360091017287669651570400785845334981297366937965395411755213681374543433678205207955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (67868015666026916903183149547485109341571574082017915575719807199470533056093037358020944525895180875199702085817551591747556 : Int) * 67162605517821778172235169619746645934455360091017287669651570400785845334981297366937965395411755213681374543433678205207955 = (67868015666026916903183149547485109341571574082017915575719807199470533056093037358020944525895180875199702085817551591747556 : Int) * 67162605517821778172235169619746645934455360091017287669651570400785845334981297366937965395411755213681374543433678205207955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G033082E2LogY ^ 2) * q11EdgeS001G033082E2LogH1)) = q11EdgeS001G033082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082E2LogY ^ 2) 0 5 q11EdgeS001G033082E2LogH1 q11EdgeS001G033082E2LogH0 q11EdgeS001G033082E2LogH1_exact hBridge32
theorem q11EdgeS001G033082E2LogP0_exact : (q11EdgeS001G033082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G033082E2LogP0 := by
  have hBridge1 : q11EdgeS001G033082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G033082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G033082E2LogP1_exact : (q11EdgeS001G033082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G033082E2LogP1 := by
  have hBridge1 : q11EdgeS001G033082E2LogP1 = N3.frac (108150921111208676103001) (3497499106536510103294809) := rfl
  have hBridge2 : q11EdgeS001G033082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G033082E2LogY = N3.frac (-328863073499) (1870160182053) := rfl
  have hInt4 : (1870160182053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1870160182053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3497499106536510103294809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-328863073499 : Int) * (-328863073499 : Int) * (3497499106536510103294809 : Int) = (108150921111208676103001 : Int) * 1870160182053 * 1870160182053 := rfl
  have hBridge8 : (q11EdgeS001G033082E2LogY * q11EdgeS001G033082E2LogY) = N3.frac (108150921111208676103001) (3497499106536510103294809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082E2LogY ^ 2) = (q11EdgeS001G033082E2LogY * q11EdgeS001G033082E2LogY) := pow_two q11EdgeS001G033082E2LogY
  have hBridge10 : (q11EdgeS001G033082E2LogY ^ 2) = N3.frac (108150921111208676103001) (3497499106536510103294809) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3497499106536510103294809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3497499106536510103294809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (108150921111208676103001 : Int) * (3497499106536510103294809 : Int) = (108150921111208676103001 : Int) * 1 * 3497499106536510103294809 := rfl
  have hBridge15 : (q11EdgeS001G033082E2LogP0 * (q11EdgeS001G033082E2LogY ^ 2)) = N3.frac (108150921111208676103001) (3497499106536510103294809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3497499106536510103294809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3497499106536510103294809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (108150921111208676103001 : Int) * 3497499106536510103294809 = (108150921111208676103001 : Int) * 3497499106536510103294809 := rfl
  have hBridge19 : (q11EdgeS001G033082E2LogP0 * (q11EdgeS001G033082E2LogY ^ 2)) = q11EdgeS001G033082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082E2LogY ^ 2) 0 q11EdgeS001G033082E2LogP0 q11EdgeS001G033082E2LogP1 q11EdgeS001G033082E2LogP0_exact hBridge19
theorem q11EdgeS001G033082E2LogP2_exact : (q11EdgeS001G033082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G033082E2LogP2 := by
  have hBridge1 : q11EdgeS001G033082E2LogP2 = N3.frac (11696621737202882499827867668424185683961206001) (12232500000223686449554967354818914622997566346481) := rfl
  have hBridge2 : q11EdgeS001G033082E2LogP1 = N3.frac (108150921111208676103001) (3497499106536510103294809) := rfl
  have hBridge3 : q11EdgeS001G033082E2LogY = N3.frac (-328863073499) (1870160182053) := rfl
  have hInt4 : (1870160182053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1870160182053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3497499106536510103294809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-328863073499 : Int) * (-328863073499 : Int) * (3497499106536510103294809 : Int) = (108150921111208676103001 : Int) * 1870160182053 * 1870160182053 := rfl
  have hBridge8 : (q11EdgeS001G033082E2LogY * q11EdgeS001G033082E2LogY) = N3.frac (108150921111208676103001) (3497499106536510103294809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082E2LogY ^ 2) = (q11EdgeS001G033082E2LogY * q11EdgeS001G033082E2LogY) := pow_two q11EdgeS001G033082E2LogY
  have hBridge10 : (q11EdgeS001G033082E2LogY ^ 2) = N3.frac (108150921111208676103001) (3497499106536510103294809) := hBridge9.trans hBridge8
  have hInt11 : (3497499106536510103294809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3497499106536510103294809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12232500000223686449554967354818914622997566346481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (108150921111208676103001 : Int) * (108150921111208676103001 : Int) * (12232500000223686449554967354818914622997566346481 : Int) = (11696621737202882499827867668424185683961206001 : Int) * 3497499106536510103294809 * 3497499106536510103294809 := rfl
  have hBridge15 : (q11EdgeS001G033082E2LogP1 * (q11EdgeS001G033082E2LogY ^ 2)) = N3.frac (11696621737202882499827867668424185683961206001) (12232500000223686449554967354818914622997566346481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12232500000223686449554967354818914622997566346481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12232500000223686449554967354818914622997566346481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11696621737202882499827867668424185683961206001 : Int) * 12232500000223686449554967354818914622997566346481 = (11696621737202882499827867668424185683961206001 : Int) * 12232500000223686449554967354818914622997566346481 := rfl
  have hBridge19 : (q11EdgeS001G033082E2LogP1 * (q11EdgeS001G033082E2LogY ^ 2)) = q11EdgeS001G033082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082E2LogY ^ 2) 1 q11EdgeS001G033082E2LogP1 q11EdgeS001G033082E2LogP2 q11EdgeS001G033082E2LogP1_exact hBridge19
theorem q11EdgeS001G033082E2LogP3_exact : (q11EdgeS001G033082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G033082E2LogP3 := by
  have hBridge1 : q11EdgeS001G033082E2LogP3 = N3.frac (1265000414767877524483082471549259792068850251285716625368152855309001) (42783157821490202996016573553994723304026699138632423636377144534582717129) := rfl
  have hBridge2 : q11EdgeS001G033082E2LogP2 = N3.frac (11696621737202882499827867668424185683961206001) (12232500000223686449554967354818914622997566346481) := rfl
  have hBridge3 : q11EdgeS001G033082E2LogY = N3.frac (-328863073499) (1870160182053) := rfl
  have hInt4 : (1870160182053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1870160182053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3497499106536510103294809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-328863073499 : Int) * (-328863073499 : Int) * (3497499106536510103294809 : Int) = (108150921111208676103001 : Int) * 1870160182053 * 1870160182053 := rfl
  have hBridge8 : (q11EdgeS001G033082E2LogY * q11EdgeS001G033082E2LogY) = N3.frac (108150921111208676103001) (3497499106536510103294809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082E2LogY ^ 2) = (q11EdgeS001G033082E2LogY * q11EdgeS001G033082E2LogY) := pow_two q11EdgeS001G033082E2LogY
  have hBridge10 : (q11EdgeS001G033082E2LogY ^ 2) = N3.frac (108150921111208676103001) (3497499106536510103294809) := hBridge9.trans hBridge8
  have hInt11 : (12232500000223686449554967354818914622997566346481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3497499106536510103294809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (42783157821490202996016573553994723304026699138632423636377144534582717129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11696621737202882499827867668424185683961206001 : Int) * (108150921111208676103001 : Int) * (42783157821490202996016573553994723304026699138632423636377144534582717129 : Int) = (1265000414767877524483082471549259792068850251285716625368152855309001 : Int) * 12232500000223686449554967354818914622997566346481 * 3497499106536510103294809 := rfl
  have hBridge15 : (q11EdgeS001G033082E2LogP2 * (q11EdgeS001G033082E2LogY ^ 2)) = N3.frac (1265000414767877524483082471549259792068850251285716625368152855309001) (42783157821490202996016573553994723304026699138632423636377144534582717129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42783157821490202996016573553994723304026699138632423636377144534582717129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (42783157821490202996016573553994723304026699138632423636377144534582717129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1265000414767877524483082471549259792068850251285716625368152855309001 : Int) * 42783157821490202996016573553994723304026699138632423636377144534582717129 = (1265000414767877524483082471549259792068850251285716625368152855309001 : Int) * 42783157821490202996016573553994723304026699138632423636377144534582717129 := rfl
  have hBridge19 : (q11EdgeS001G033082E2LogP2 * (q11EdgeS001G033082E2LogY ^ 2)) = q11EdgeS001G033082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082E2LogY ^ 2) 2 q11EdgeS001G033082E2LogP2 q11EdgeS001G033082E2LogP3 q11EdgeS001G033082E2LogP2_exact hBridge19
theorem q11EdgeS001G033082E2LogP4_exact : (q11EdgeS001G033082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G033082E2LogP4 := by
  have hBridge1 : q11EdgeS001G033082E2LogP4 = N3.frac (136810960063206976884128232766436082339597477995689132309213183721508587473999684342358412001) (149634056255472488988412311963359253206764181531677366782996832119189261782639956905995450541083361) := rfl
  have hBridge2 : q11EdgeS001G033082E2LogP3 = N3.frac (1265000414767877524483082471549259792068850251285716625368152855309001) (42783157821490202996016573553994723304026699138632423636377144534582717129) := rfl
  have hBridge3 : q11EdgeS001G033082E2LogY = N3.frac (-328863073499) (1870160182053) := rfl
  have hInt4 : (1870160182053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1870160182053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3497499106536510103294809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-328863073499 : Int) * (-328863073499 : Int) * (3497499106536510103294809 : Int) = (108150921111208676103001 : Int) * 1870160182053 * 1870160182053 := rfl
  have hBridge8 : (q11EdgeS001G033082E2LogY * q11EdgeS001G033082E2LogY) = N3.frac (108150921111208676103001) (3497499106536510103294809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082E2LogY ^ 2) = (q11EdgeS001G033082E2LogY * q11EdgeS001G033082E2LogY) := pow_two q11EdgeS001G033082E2LogY
  have hBridge10 : (q11EdgeS001G033082E2LogY ^ 2) = N3.frac (108150921111208676103001) (3497499106536510103294809) := hBridge9.trans hBridge8
  have hInt11 : (42783157821490202996016573553994723304026699138632423636377144534582717129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3497499106536510103294809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (149634056255472488988412311963359253206764181531677366782996832119189261782639956905995450541083361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1265000414767877524483082471549259792068850251285716625368152855309001 : Int) * (108150921111208676103001 : Int) * (149634056255472488988412311963359253206764181531677366782996832119189261782639956905995450541083361 : Int) = (136810960063206976884128232766436082339597477995689132309213183721508587473999684342358412001 : Int) * 42783157821490202996016573553994723304026699138632423636377144534582717129 * 3497499106536510103294809 := rfl
  have hBridge15 : (q11EdgeS001G033082E2LogP3 * (q11EdgeS001G033082E2LogY ^ 2)) = N3.frac (136810960063206976884128232766436082339597477995689132309213183721508587473999684342358412001) (149634056255472488988412311963359253206764181531677366782996832119189261782639956905995450541083361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (149634056255472488988412311963359253206764181531677366782996832119189261782639956905995450541083361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (149634056255472488988412311963359253206764181531677366782996832119189261782639956905995450541083361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (136810960063206976884128232766436082339597477995689132309213183721508587473999684342358412001 : Int) * 149634056255472488988412311963359253206764181531677366782996832119189261782639956905995450541083361 = (136810960063206976884128232766436082339597477995689132309213183721508587473999684342358412001 : Int) * 149634056255472488988412311963359253206764181531677366782996832119189261782639956905995450541083361 := rfl
  have hBridge19 : (q11EdgeS001G033082E2LogP3 * (q11EdgeS001G033082E2LogY ^ 2)) = q11EdgeS001G033082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082E2LogY ^ 2) 3 q11EdgeS001G033082E2LogP3 q11EdgeS001G033082E2LogP4 q11EdgeS001G033082E2LogP3_exact hBridge19
theorem q11EdgeS001G033082E2LogP5_exact : (q11EdgeS001G033082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G033082E2LogP5 := by
  have hBridge1 : q11EdgeS001G033082E2LogP5 = N3.frac (14796231348944618508653968566509328198876568073300314506832864547553758325117119287448136908546654124040979470515001) (523344978060948920822611711322701137151600208501433410412869379746383210402451667794321808275935754911802918520262427573049) := rfl
  have hBridge2 : q11EdgeS001G033082E2LogP4 = N3.frac (136810960063206976884128232766436082339597477995689132309213183721508587473999684342358412001) (149634056255472488988412311963359253206764181531677366782996832119189261782639956905995450541083361) := rfl
  have hBridge3 : q11EdgeS001G033082E2LogY = N3.frac (-328863073499) (1870160182053) := rfl
  have hInt4 : (1870160182053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1870160182053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3497499106536510103294809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-328863073499 : Int) * (-328863073499 : Int) * (3497499106536510103294809 : Int) = (108150921111208676103001 : Int) * 1870160182053 * 1870160182053 := rfl
  have hBridge8 : (q11EdgeS001G033082E2LogY * q11EdgeS001G033082E2LogY) = N3.frac (108150921111208676103001) (3497499106536510103294809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082E2LogY ^ 2) = (q11EdgeS001G033082E2LogY * q11EdgeS001G033082E2LogY) := pow_two q11EdgeS001G033082E2LogY
  have hBridge10 : (q11EdgeS001G033082E2LogY ^ 2) = N3.frac (108150921111208676103001) (3497499106536510103294809) := hBridge9.trans hBridge8
  have hInt11 : (149634056255472488988412311963359253206764181531677366782996832119189261782639956905995450541083361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3497499106536510103294809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (523344978060948920822611711322701137151600208501433410412869379746383210402451667794321808275935754911802918520262427573049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (136810960063206976884128232766436082339597477995689132309213183721508587473999684342358412001 : Int) * (108150921111208676103001 : Int) * (523344978060948920822611711322701137151600208501433410412869379746383210402451667794321808275935754911802918520262427573049 : Int) = (14796231348944618508653968566509328198876568073300314506832864547553758325117119287448136908546654124040979470515001 : Int) * 149634056255472488988412311963359253206764181531677366782996832119189261782639956905995450541083361 * 3497499106536510103294809 := rfl
  have hBridge15 : (q11EdgeS001G033082E2LogP4 * (q11EdgeS001G033082E2LogY ^ 2)) = N3.frac (14796231348944618508653968566509328198876568073300314506832864547553758325117119287448136908546654124040979470515001) (523344978060948920822611711322701137151600208501433410412869379746383210402451667794321808275935754911802918520262427573049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (523344978060948920822611711322701137151600208501433410412869379746383210402451667794321808275935754911802918520262427573049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (523344978060948920822611711322701137151600208501433410412869379746383210402451667794321808275935754911802918520262427573049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14796231348944618508653968566509328198876568073300314506832864547553758325117119287448136908546654124040979470515001 : Int) * 523344978060948920822611711322701137151600208501433410412869379746383210402451667794321808275935754911802918520262427573049 = (14796231348944618508653968566509328198876568073300314506832864547553758325117119287448136908546654124040979470515001 : Int) * 523344978060948920822611711322701137151600208501433410412869379746383210402451667794321808275935754911802918520262427573049 := rfl
  have hBridge19 : (q11EdgeS001G033082E2LogP4 * (q11EdgeS001G033082E2LogY ^ 2)) = q11EdgeS001G033082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082E2LogY ^ 2) 4 q11EdgeS001G033082E2LogP4 q11EdgeS001G033082E2LogP5 q11EdgeS001G033082E2LogP4_exact hBridge19
theorem q11EdgeS001G033082E2LogP6_exact : (q11EdgeS001G033082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G033082E2LogP6 := by
  have hBridge1 : q11EdgeS001G033082E2LogP6 = N3.frac (1600226049362902169334424817618180637236759749412179660171719408692668774011918267227216788529972542976132210560040720555420225791191618001) (1830398593178538332327048500361725849062447105037933306657993367094098690859670387382991019937778454021510578637943167022928936404480605024430002641) := rfl
  have hBridge2 : q11EdgeS001G033082E2LogP5 = N3.frac (14796231348944618508653968566509328198876568073300314506832864547553758325117119287448136908546654124040979470515001) (523344978060948920822611711322701137151600208501433410412869379746383210402451667794321808275935754911802918520262427573049) := rfl
  have hBridge3 : q11EdgeS001G033082E2LogY = N3.frac (-328863073499) (1870160182053) := rfl
  have hInt4 : (1870160182053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1870160182053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3497499106536510103294809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-328863073499 : Int) * (-328863073499 : Int) * (3497499106536510103294809 : Int) = (108150921111208676103001 : Int) * 1870160182053 * 1870160182053 := rfl
  have hBridge8 : (q11EdgeS001G033082E2LogY * q11EdgeS001G033082E2LogY) = N3.frac (108150921111208676103001) (3497499106536510103294809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082E2LogY ^ 2) = (q11EdgeS001G033082E2LogY * q11EdgeS001G033082E2LogY) := pow_two q11EdgeS001G033082E2LogY
  have hBridge10 : (q11EdgeS001G033082E2LogY ^ 2) = N3.frac (108150921111208676103001) (3497499106536510103294809) := hBridge9.trans hBridge8
  have hInt11 : (523344978060948920822611711322701137151600208501433410412869379746383210402451667794321808275935754911802918520262427573049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3497499106536510103294809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1830398593178538332327048500361725849062447105037933306657993367094098690859670387382991019937778454021510578637943167022928936404480605024430002641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14796231348944618508653968566509328198876568073300314506832864547553758325117119287448136908546654124040979470515001 : Int) * (108150921111208676103001 : Int) * (1830398593178538332327048500361725849062447105037933306657993367094098690859670387382991019937778454021510578637943167022928936404480605024430002641 : Int) = (1600226049362902169334424817618180637236759749412179660171719408692668774011918267227216788529972542976132210560040720555420225791191618001 : Int) * 523344978060948920822611711322701137151600208501433410412869379746383210402451667794321808275935754911802918520262427573049 * 3497499106536510103294809 := rfl
  have hBridge15 : (q11EdgeS001G033082E2LogP5 * (q11EdgeS001G033082E2LogY ^ 2)) = N3.frac (1600226049362902169334424817618180637236759749412179660171719408692668774011918267227216788529972542976132210560040720555420225791191618001) (1830398593178538332327048500361725849062447105037933306657993367094098690859670387382991019937778454021510578637943167022928936404480605024430002641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1830398593178538332327048500361725849062447105037933306657993367094098690859670387382991019937778454021510578637943167022928936404480605024430002641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1830398593178538332327048500361725849062447105037933306657993367094098690859670387382991019937778454021510578637943167022928936404480605024430002641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1600226049362902169334424817618180637236759749412179660171719408692668774011918267227216788529972542976132210560040720555420225791191618001 : Int) * 1830398593178538332327048500361725849062447105037933306657993367094098690859670387382991019937778454021510578637943167022928936404480605024430002641 = (1600226049362902169334424817618180637236759749412179660171719408692668774011918267227216788529972542976132210560040720555420225791191618001 : Int) * 1830398593178538332327048500361725849062447105037933306657993367094098690859670387382991019937778454021510578637943167022928936404480605024430002641 := rfl
  have hBridge19 : (q11EdgeS001G033082E2LogP5 * (q11EdgeS001G033082E2LogY ^ 2)) = q11EdgeS001G033082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082E2LogY ^ 2) 5 q11EdgeS001G033082E2LogP5 q11EdgeS001G033082E2LogP6 q11EdgeS001G033082E2LogP5_exact hBridge19
def q11EdgeS001G033082E2LogPositive : QI := ⟨((-1915001049327 : Rat) / 1099511627776), ((-1915001048627 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G033082E2LogPositive_exact : logPos q11EdgeS001G033082E2LogArgument q11EdgeS001G033082E2LogK = q11EdgeS001G033082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G033082E2LogArgument q11EdgeS001G033082E2LogK q11EdgeS001G033082E2LogDown q11EdgeS001G033082E2LogUp q11EdgeS001G033082E2LogY q11EdgeS001G033082E2LogH0 q11EdgeS001G033082E2LogP6 q11EdgeS001G033082E2LogPositive
    q11EdgeS001G033082E2LogDown_exact q11EdgeS001G033082E2LogUp_exact q11EdgeS001G033082E2LogY_exact q11EdgeS001G033082E2LogH0_exact q11EdgeS001G033082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082E2LogDown = N3.frac (770648554277) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G033082E2LogUp = N3.frac (385324277139) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G033082E2LogY = N3.frac (-328863073499) (1870160182053) := rfl
  have hBridge7 : q11EdgeS001G033082E2LogH0 = N3.frac (67868015666026916903183149547485109341571574082017915575719807199470533056093037358020944525895180875199702085817551591747556) (67162605517821778172235169619746645934455360091017287669651570400785845334981297366937965395411755213681374543433678205207955) := rfl
  have hBridge8 : q11EdgeS001G033082E2LogP6 = N3.frac (1600226049362902169334424817618180637236759749412179660171719408692668774011918267227216788529972542976132210560040720555420225791191618001) (1830398593178538332327048500361725849062447105037933306657993367094098690859670387382991019937778454021510578637943167022928936404480605024430002641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (770648554277 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 770648554276 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G033082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1870160182053 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1870160182052 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-328863073499 : Int) * 1 < (0 : Int) * 1870160182053 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 328863073498 rfl
  have hBridge16 : q11EdgeS001G033082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G033082E2LogY) = N3.frac (328863073499) (1870160182053) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-328863073499) (1870160182053))
  have hInt18 : (1870160182053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (67162605517821778172235169619746645934455360091017287669651570400785845334981297366937965395411755213681374543433678205207955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (125604830562363399002595506405994722144517168533218561358245853023811002685934123853102834907040662261314631332483207387983127415523831615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-328863073499 : Int) * (67868015666026916903183149547485109341571574082017915575719807199470533056093037358020944525895180875199702085817551591747556 : Int) * (125604830562363399002595506405994722144517168533218561358245853023811002685934123853102834907040662261314631332483207387983127415523831615 : Int) = (-22319284224207893410843885576692904104005304063503781224212719854869587266310633634452994656800868576930698773351121074621100950681618444 : Int) * 1870160182053 * 67162605517821778172235169619746645934455360091017287669651570400785845334981297366937965395411755213681374543433678205207955 := rfl
  have hBridge22 : (q11EdgeS001G033082E2LogY * q11EdgeS001G033082E2LogH0) = N3.frac (-22319284224207893410843885576692904104005304063503781224212719854869587266310633634452994656800868576930698773351121074621100950681618444) (125604830562363399002595506405994722144517168533218561358245853023811002685934123853102834907040662261314631332483207387983127415523831615) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (125604830562363399002595506405994722144517168533218561358245853023811002685934123853102834907040662261314631332483207387983127415523831615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (125604830562363399002595506405994722144517168533218561358245853023811002685934123853102834907040662261314631332483207387983127415523831615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-22319284224207893410843885576692904104005304063503781224212719854869587266310633634452994656800868576930698773351121074621100950681618444 : Int) * (125604830562363399002595506405994722144517168533218561358245853023811002685934123853102834907040662261314631332483207387983127415523831615 : Int) = (-44638568448415786821687771153385808208010608127007562448425439709739174532621267268905989313601737153861397546702242149242201901363236888 : Int) * 1 * 125604830562363399002595506405994722144517168533218561358245853023811002685934123853102834907040662261314631332483207387983127415523831615 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G033082E2LogY * q11EdgeS001G033082E2LogH0)) = N3.frac (-44638568448415786821687771153385808208010608127007562448425439709739174532621267268905989313601737153861397546702242149242201901363236888) (125604830562363399002595506405994722144517168533218561358245853023811002685934123853102834907040662261314631332483207387983127415523831615) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1870160182053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1830398593178538332327048500361725849062447105037933306657993367094098690859670387382991019937778454021510578637943167022928936404480605024430002641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3423138566248330331517192038572645850235902077323424166250385152412366067280070138743747520082499906305249113723601166013068165731485107537395600251647830801973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (328863073499 : Int) * (1600226049362902169334424817618180637236759749412179660171719408692668774011918267227216788529972542976132210560040720555420225791191618001 : Int) * (3423138566248330331517192038572645850235902077323424166250385152412366067280070138743747520082499906305249113723601166013068165731485107537395600251647830801973 : Int) = (526255256886646498237773492707257409022251177735542461628845002862101950530343698217124917659539100565211703364148015436450081817199824497455594455499 : Int) * 1870160182053 * 1830398593178538332327048500361725849062447105037933306657993367094098690859670387382991019937778454021510578637943167022928936404480605024430002641 := rfl
  have hBridge32 : ((-q11EdgeS001G033082E2LogY) * q11EdgeS001G033082E2LogP6) = N3.frac (526255256886646498237773492707257409022251177735542461628845002862101950530343698217124917659539100565211703364148015436450081817199824497455594455499) (3423138566248330331517192038572645850235902077323424166250385152412366067280070138743747520082499906305249113723601166013068165731485107537395600251647830801973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1870160182053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1870160182053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3497499106536510103294809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-328863073499 : Int) * (-328863073499 : Int) * (3497499106536510103294809 : Int) = (108150921111208676103001 : Int) * 1870160182053 * 1870160182053 := rfl
  have hBridge37 : (q11EdgeS001G033082E2LogY * q11EdgeS001G033082E2LogY) = N3.frac (108150921111208676103001) (3497499106536510103294809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G033082E2LogY ^ 2) = (q11EdgeS001G033082E2LogY * q11EdgeS001G033082E2LogY) := pow_two q11EdgeS001G033082E2LogY
  have hBridge39 : (q11EdgeS001G033082E2LogY ^ 2) = N3.frac (108150921111208676103001) (3497499106536510103294809) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3497499106536510103294809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3497499106536510103294809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3497499106536510103294809 - (108150921111208676103001 : Int) * 1) * (3497499106536510103294809 : Int) = (3389348185425301427191808 : Int) * 1 * 3497499106536510103294809 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G033082E2LogY ^ 2)) = N3.frac (3389348185425301427191808) (3497499106536510103294809) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3423138566248330331517192038572645850235902077323424166250385152412366067280070138743747520082499906305249113723601166013068165731485107537395600251647830801973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3497499106536510103294809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3317287048419731138339503381988525680786329416451865954411594416939733940738668462663629012595604718298523345340061600925777611002830223062066836493641634021376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3389348185425301427191808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (526255256886646498237773492707257409022251177735542461628845002862101950530343698217124917659539100565211703364148015436450081817199824497455594455499 : Int) * 3497499106536510103294809 * (3317287048419731138339503381988525680786329416451865954411594416939733940738668462663629012595604718298523345340061600925777611002830223062066836493641634021376 : Int) = (526255256886646498237773492707257409022251177735542461628845002862101950530343698217124917659539100565211703364148015436450081817199824497455594455499 : Int) * 3423138566248330331517192038572645850235902077323424166250385152412366067280070138743747520082499906305249113723601166013068165731485107537395600251647830801973 * (3389348185425301427191808 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G033082E2LogY) * q11EdgeS001G033082E2LogP6) / ((1 : Rat) - (q11EdgeS001G033082E2LogY ^ 2))) = N3.frac (526255256886646498237773492707257409022251177735542461628845002862101950530343698217124917659539100565211703364148015436450081817199824497455594455499) (3317287048419731138339503381988525680786329416451865954411594416939733940738668462663629012595604718298523345340061600925777611002830223062066836493641634021376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3317287048419731138339503381988525680786329416451865954411594416939733940738668462663629012595604718298523345340061600925777611002830223062066836493641634021376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1658643524209865569169751690994262840393164708225932977205797208469866970369334231331814506297802359149261672670030800462888805501415111531033418246820817010688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (526255256886646498237773492707257409022251177735542461628845002862101950530343698217124917659539100565211703364148015436450081817199824497455594455499 : Int) * (1658643524209865569169751690994262840393164708225932977205797208469866970369334231331814506297802359149261672670030800462888805501415111531033418246820817010688 : Int) = (526255256886646498237773492707257409022251177735542461628845002862101950530343698217124917659539100565211703364148015436450081817199824497455594455499 : Int) * 1 * 3317287048419731138339503381988525680786329416451865954411594416939733940738668462663629012595604718298523345340061600925777611002830223062066836493641634021376 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G033082E2LogY) * q11EdgeS001G033082E2LogP6) / ((1 : Rat) - (q11EdgeS001G033082E2LogY ^ 2)))) = N3.frac (526255256886646498237773492707257409022251177735542461628845002862101950530343698217124917659539100565211703364148015436450081817199824497455594455499) (1658643524209865569169751690994262840393164708225932977205797208469866970369334231331814506297802359149261672670030800462888805501415111531033418246820817010688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS001G033082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS001G033082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS001G033082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS001G033082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((385324277139 : Int) * 1099511627776 - (770648554277 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G033082E2LogUp - q11EdgeS001G033082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (770648554277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (770648554277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (770648554277 : Int) = (1 : Int) * 1099511627776 * (770648554277 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G033082E2LogUp - q11EdgeS001G033082E2LogDown) / q11EdgeS001G033082E2LogDown) = N3.frac (1) (770648554277) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (125604830562363399002595506405994722144517168533218561358245853023811002685934123853102834907040662261314631332483207387983127415523831615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1658643524209865569169751690994262840393164708225932977205797208469866970369334231331814506297802359149261672670030800462888805501415111531033418246820817010688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (91225393831542606304336343004684456221624058952426313746318846465842683370313382723249797846379129753209391996851694025458884302577831134206838003575144935587840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-44638568448415786821687771153385808208010608127007562448425439709739174532621267268905989313601737153861397546702242149242201901363236888 : Int) * 1658643524209865569169751690994262840393164708225932977205797208469866970369334231331814506297802359149261672670030800462888805501415111531033418246820817010688 - (526255256886646498237773492707257409022251177735542461628845002862101950530343698217124917659539100565211703364148015436450081817199824497455594455499 : Int) * 125604830562363399002595506405994722144517168533218561358245853023811002685934123853102834907040662261314631332483207387983127415523831615) * (91225393831542606304336343004684456221624058952426313746318846465842683370313382723249797846379129753209391996851694025458884302577831134206838003575144935587840 : Int) = (-32420496665505716284125159622428017351740064332900210668489363774035779009265658488448465492895993396601025424506255849485104951276002015267760583667654605841053 : Int) * 125604830562363399002595506405994722144517168533218561358245853023811002685934123853102834907040662261314631332483207387983127415523831615 * 1658643524209865569169751690994262840393164708225932977205797208469866970369334231331814506297802359149261672670030800462888805501415111531033418246820817010688 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G033082E2LogY * q11EdgeS001G033082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G033082E2LogY) * q11EdgeS001G033082E2LogP6) / ((1 : Rat) - (q11EdgeS001G033082E2LogY ^ 2))))) = N3.frac (-32420496665505716284125159622428017351740064332900210668489363774035779009265658488448465492895993396601025424506255849485104951276002015267760583667654605841053) (91225393831542606304336343004684456221624058952426313746318846465842683370313382723249797846379129753209391996851694025458884302577831134206838003575144935587840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G033082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (91225393831542606304336343004684456221624058952426313746318846465842683370313382723249797846379129753209391996851694025458884302577831134206838003575144935587840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (8699931510118733053620943356007047292864232917063361525184521338066356980353678009343127998960412001915873717961472895189178877122672189160045433385385984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-32420496665505716284125159622428017351740064332900210668489363774035779009265658488448465492895993396601025424506255849485104951276002015267760583667654605841053 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 91225393831542606304336343004684456221624058952426313746318846465842683370313382723249797846379129753209391996851694025458884302577831134206838003575144935587840) * (8699931510118733053620943356007047292864232917063361525184521338066356980353678009343127998960412001915873717961472895189178877122672189160045433385385984000000000000000000000 : Int) = (-15152525494109581399449457357741458388256611120596030757501650025977585801925575886346260208860803072965318787571687983881569104930711427511130977668680328948556014912248372749 : Int) * 91225393831542606304336343004684456221624058952426313746318846465842683370313382723249797846379129753209391996851694025458884302577831134206838003575144935587840 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G033082E2LogY * q11EdgeS001G033082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G033082E2LogY) * q11EdgeS001G033082E2LogP6) / ((1 : Rat) - (q11EdgeS001G033082E2LogY ^ 2))))) + ((q11EdgeS001G033082E2LogK : Rat) * L2.hi)) = N3.frac (-15152525494109581399449457357741458388256611120596030757501650025977585801925575886346260208860803072965318787571687983881569104930711427511130977668680328948556014912248372749) (8699931510118733053620943356007047292864232917063361525184521338066356980353678009343127998960412001915873717961472895189178877122672189160045433385385984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (125604830562363399002595506405994722144517168533218561358245853023811002685934123853102834907040662261314631332483207387983127415523831615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1658643524209865569169751690994262840393164708225932977205797208469866970369334231331814506297802359149261672670030800462888805501415111531033418246820817010688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (91225393831542606304336343004684456221624058952426313746318846465842683370313382723249797846379129753209391996851694025458884302577831134206838003575144935587840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-44638568448415786821687771153385808208010608127007562448425439709739174532621267268905989313601737153861397546702242149242201901363236888 : Int) * 1658643524209865569169751690994262840393164708225932977205797208469866970369334231331814506297802359149261672670030800462888805501415111531033418246820817010688 + (526255256886646498237773492707257409022251177735542461628845002862101950530343698217124917659539100565211703364148015436450081817199824497455594455499 : Int) * 125604830562363399002595506405994722144517168533218561358245853023811002685934123853102834907040662261314631332483207387983127415523831615) * (91225393831542606304336343004684456221624058952426313746318846465842683370313382723249797846379129753209391996851694025458884302577831134206838003575144935587840 : Int) = (-32420496607617638026594044816272933153941749340452581117579692994862828694434443930110658689012252454051724362332968479428823253266493015375779888947539215736163 : Int) * 125604830562363399002595506405994722144517168533218561358245853023811002685934123853102834907040662261314631332483207387983127415523831615 * 1658643524209865569169751690994262840393164708225932977205797208469866970369334231331814506297802359149261672670030800462888805501415111531033418246820817010688 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G033082E2LogY * q11EdgeS001G033082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G033082E2LogY) * q11EdgeS001G033082E2LogP6) / ((1 : Rat) - (q11EdgeS001G033082E2LogY ^ 2))))) = N3.frac (-32420496607617638026594044816272933153941749340452581117579692994862828694434443930110658689012252454051724362332968479428823253266493015375779888947539215736163) (91225393831542606304336343004684456221624058952426313746318846465842683370313382723249797846379129753209391996851694025458884302577831134206838003575144935587840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (91225393831542606304336343004684456221624058952426313746318846465842683370313382723249797846379129753209391996851694025458884302577831134206838003575144935587840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (770648554277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (91225393831542606304336343004684456221624058952426313746318846465842683370313382723249797846379129753209391996851694025458884302577831134206838003575144935587840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-32420496607617638026594044816272933153941749340452581117579692994862828694434443930110658689012252454051724362332968479428823253266493015375779888947539215736163 : Int) * 770648554277 + (1 : Int) * 91225393831542606304336343004684456221624058952426313746318846465842683370313382723249797846379129753209391996851694025458884302577831134206838003575144935587840) * (91225393831542606304336343004684456221624058952426313746318846465842683370313382723249797846379129753209391996851694025458884302577831134206838003575144935587840 : Int) = (-32420496607499263193701342369713800616715442232621510055733232137667929981858833569610495714769255750808615386156432105111625587649910114570409186064057060646243 : Int) * 91225393831542606304336343004684456221624058952426313746318846465842683370313382723249797846379129753209391996851694025458884302577831134206838003575144935587840 * 770648554277 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G033082E2LogY * q11EdgeS001G033082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G033082E2LogY) * q11EdgeS001G033082E2LogP6) / ((1 : Rat) - (q11EdgeS001G033082E2LogY ^ 2))))) + ((q11EdgeS001G033082E2LogUp - q11EdgeS001G033082E2LogDown) / q11EdgeS001G033082E2LogDown)) = N3.frac (-32420496607499263193701342369713800616715442232621510055733232137667929981858833569610495714769255750808615386156432105111625587649910114570409186064057060646243) (91225393831542606304336343004684456221624058952426313746318846465842683370313382723249797846379129753209391996851694025458884302577831134206838003575144935587840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G033082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (91225393831542606304336343004684456221624058952426313746318846465842683370313382723249797846379129753209391996851694025458884302577831134206838003575144935587840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (8699931510118733053620943356007047292864232917063361525184521338066356980353678009343127998960412001915873717961472895189178877122672189160045433385385984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-32420496607499263193701342369713800616715442232621510055733232137667929981858833569610495714769255750808615386156432105111625587649910114570409186064057060646243 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 91225393831542606304336343004684456221624058952426313746318846465842683370313382723249797846379129753209391996851694025458884302577831134206838003575144935587840) * (8699931510118733053620943356007047292864232917063361525184521338066356980353678009343127998960412001915873717961472895189178877122672189160045433385385984000000000000000000000 : Int) = (-15152525488577654949615943331063630367432818206559464068468200876438334316587416076111269598273934366143981122581970309256182089814993035258373984736479591237295822421942444531 : Int) * 91225393831542606304336343004684456221624058952426313746318846465842683370313382723249797846379129753209391996851694025458884302577831134206838003575144935587840 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G033082E2LogY * q11EdgeS001G033082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G033082E2LogY) * q11EdgeS001G033082E2LogP6) / ((1 : Rat) - (q11EdgeS001G033082E2LogY ^ 2))))) + ((q11EdgeS001G033082E2LogUp - q11EdgeS001G033082E2LogDown) / q11EdgeS001G033082E2LogDown)) + ((q11EdgeS001G033082E2LogK : Rat) * L2.lo)) = N3.frac (-15152525488577654949615943331063630367432818206559464068468200876438334316587416076111269598273934366143981122581970309256182089814993035258373984736479591237295822421942444531) (8699931510118733053620943356007047292864232917063361525184521338066356980353678009343127998960412001915873717961472895189178877122672189160045433385385984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (8699931510118733053620943356007047292864232917063361525184521338066356980353678009343127998960412001915873717961472895189178877122672189160045433385385984000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1915001049327 : Int) * 8699931510118733053620943356007047292864232917063361525184521338066356980353678009343127998960412001915873717961472895189178877122672189160045433385385984000000000000000000000 ≤ (-15152525494109581399449457357741458388256611120596030757501650025977585801925575886346260208860803072965318787571687983881569104930711427511130977668680328948556014912248372749 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4640971817260554006913627209724819523306266569115956626807675767568253473184092591063423442462344956540028196142542498022967387238990060779623250900474247118061878739810123776 rfl
  have hInt115 : (-15152525494109581399449457357741458388256611120596030757501650025977585801925575886346260208860803072965318787571687983881569104930711427511130977668680328948556014912248372749 : Int) * 1099511627776 < ((-1915001049327 : Int)+1) * 8699931510118733053620943356007047292864232917063361525184521338066356980353678009343127998960412001915873717961472895189178877122672189160045433385385984000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4058959692858179046707316146282227769557966347947404898376845570498103507169585418279704556498067045375845521818930397166211489883682128380422182484911736881938121260189876223 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G033082E2LogY * q11EdgeS001G033082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G033082E2LogY) * q11EdgeS001G033082E2LogP6) / ((1 : Rat) - (q11EdgeS001G033082E2LogY ^ 2))))) + ((q11EdgeS001G033082E2LogK : Rat) * L2.hi))) = N3.frac (-1915001049327) 1099511627776 := root129_rdn_cert (-1915001049327 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (8699931510118733053620943356007047292864232917063361525184521338066356980353678009343127998960412001915873717961472895189178877122672189160045433385385984000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1915001048627 : Int)-1) * 8699931510118733053620943356007047292864232917063361525184521338066356980353678009343127998960412001915873717961472895189178877122672189160045433385385984000000000000000000000 < (-15152525488577654949615943331063630367432818206559464068468200876438334316587416076111269598273934366143981122581970309256182089814993035258373984736479591237295822421942444531 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5806301837821961196541198064951733193887336587372733044452501507970614965860955378661102657059446459927746071109796764644378747941638760558825641411394360405424113935601106943 rfl
  have hInt119 : (-15152525488577654949615943331063630367432818206559464068468200876438334316587416076111269598273934366143981122581970309256182089814993035258373984736479591237295822421942444531 : Int) * 1099511627776 ≤ (-1915001048627 : Int) * 8699931510118733053620943356007047292864232917063361525184521338066356980353678009343127998960412001915873717961472895189178877122672189160045433385385984000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2893629672296771857079745291055314098976896329690628480732019830095742014492722630682025341900965541988127646851676130544800129181033428601219791973991623594575886064398893056 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G033082E2LogY * q11EdgeS001G033082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G033082E2LogY) * q11EdgeS001G033082E2LogP6) / ((1 : Rat) - (q11EdgeS001G033082E2LogY ^ 2))))) + ((q11EdgeS001G033082E2LogUp - q11EdgeS001G033082E2LogDown) / q11EdgeS001G033082E2LogDown)) + ((q11EdgeS001G033082E2LogK : Rat) * L2.lo))) = N3.frac (-1915001048627) 1099511627776 := root129_rup_cert (-1915001048627 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G033082E2LogPositive.lo = N3.frac (-1915001049327) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G033082E2LogPositive.hi = N3.frac (-1915001048627) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1915001049327 : Int) * 1099511627776 = (-1915001049327 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G033082E2LogY * q11EdgeS001G033082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G033082E2LogY) * q11EdgeS001G033082E2LogP6) / ((1 : Rat) - (q11EdgeS001G033082E2LogY ^ 2))))) + ((q11EdgeS001G033082E2LogK : Rat) * L2.hi))) = q11EdgeS001G033082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1915001048627 : Int) * 1099511627776 = (-1915001048627 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G033082E2LogY * q11EdgeS001G033082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G033082E2LogY) * q11EdgeS001G033082E2LogP6) / ((1 : Rat) - (q11EdgeS001G033082E2LogY ^ 2))))) + ((q11EdgeS001G033082E2LogUp - q11EdgeS001G033082E2LogDown) / q11EdgeS001G033082E2LogDown)) + ((q11EdgeS001G033082E2LogK : Rat) * L2.lo))) = q11EdgeS001G033082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G033082E2LogValue : QI := ⟨((-1915001049327 : Rat) / 1099511627776), ((-1915001048627 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G033082E2LogValue_exact : logI q11EdgeS001G033082E2LogArgument = q11EdgeS001G033082E2LogValue := by
  refine q11LogI082_exact q11EdgeS001G033082E2LogArgument q11EdgeS001G033082E2LogK q11EdgeS001G033082E2LogPositive q11EdgeS001G033082E2LogValue q11EdgeS001G033082E2LogK_exact q11EdgeS001G033082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082E2LogArgument = N3.frac (4408576709231510014317701245537921236232241) (25159491064179920738934272409712206025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25159491064179920738934272409712206025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25159491064179920738934272409712206024999999 rfl
  have hInt7 : (0 : Int) * 25159491064179920738934272409712206025000000 < (4408576709231510014317701245537921236232241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4408576709231510014317701245537921236232240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G033082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G033082E2LogPositive.lo = N3.frac (-1915001049327) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G033082E2LogPositive.hi = N3.frac (-1915001048627) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G033082E2LogValue.lo = N3.frac (-1915001049327) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G033082E2LogValue.hi = N3.frac (-1915001048627) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1915001049327 : Int) * 1099511627776 = (-1915001049327 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G033082E2LogPositive.lo = q11EdgeS001G033082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1915001048627 : Int) * 1099511627776 = (-1915001048627 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G033082E2LogPositive.hi = q11EdgeS001G033082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G033082E2AtanMagnitude : Rat := ((1997760753100257678329 : Rat) / 646164594050000000000)
def q11EdgeS001G033082E2AtanReduced : Rat := ((646164594050000000000 : Rat) / 1997760753100257678329)
def q11EdgeS001G033082E2AtanRatio : Rat := ((586897623099742321671 : Rat) / 8637207606451030713316)
def q11EdgeS001G033082E2AtanDown : Rat := ((37355867215 : Rat) / 549755813888)
def q11EdgeS001G033082E2AtanUp : Rat := ((74711734431 : Rat) / 1099511627776)
def q11EdgeS001G033082E2AtanIndex : Nat := 1
theorem q11EdgeS001G033082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G033082E2AtanArgument = q11EdgeS001G033082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS001G033082E2AtanArgument = N3.frac (1997760753100257678329) (646164594050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (646164594050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 646164594049999999999 rfl
  have hInt5 : (0 : Int) * 646164594050000000000 ≤ (1997760753100257678329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1997760753100257678329 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G033082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G033082E2AtanMagnitude = N3.frac (1997760753100257678329) (646164594050000000000) := rfl
  have hInt8 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1997760753100257678329 : Int) * 646164594050000000000 = (1997760753100257678329 : Int) * 646164594050000000000 := rfl
  have hBridge11 : q11EdgeS001G033082E2AtanArgument = q11EdgeS001G033082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G033082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS001G033082E2AtanMagnitude = q11EdgeS001G033082E2AtanReduced := by
  have hBridge1 : q11EdgeS001G033082E2AtanMagnitude = N3.frac (1997760753100257678329) (646164594050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (646164594050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 646164594049999999999 rfl
  have hInt5 : (1 : Int) * 646164594050000000000 < (1997760753100257678329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1351596159050257678328 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G033082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1997760753100257678329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1997760753100257678329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 646164594050000000000 * (1997760753100257678329 : Int) = (646164594050000000000 : Int) * 1 * (1997760753100257678329 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G033082E2AtanMagnitude) = N3.frac (646164594050000000000) (1997760753100257678329) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G033082E2AtanReduced = N3.frac (646164594050000000000) (1997760753100257678329) := rfl
  have hInt14 : (1997760753100257678329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1997760753100257678329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (646164594050000000000 : Int) * 1997760753100257678329 = (646164594050000000000 : Int) * 1997760753100257678329 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G033082E2AtanMagnitude) = q11EdgeS001G033082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G033082E2AtanIndex_exact : atIdx q11EdgeS001G033082E2AtanReduced = q11EdgeS001G033082E2AtanIndex := by
  have hBridge1 : q11EdgeS001G033082E2AtanReduced = N3.frac (646164594050000000000) (1997760753100257678329) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1997760753100257678329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1997760753100257678328 rfl
  have hInt12 : (1 : Int) * 1997760753100257678329 ≤ (646164594050000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3171555999299742321671 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS001G033082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1997760753100257678329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1997760753100257678328 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (646164594050000000000 : Int) * 8 < (3 : Int) * 1997760753100257678329 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 823965506900773034986 rfl
  have hBridge25 : q11EdgeS001G033082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS001G033082E2AtanIndex]
theorem q11EdgeS001G033082E2AtanRatio_exact : (q11EdgeS001G033082E2AtanReduced - (q11EdgeS001G033082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS001G033082E2AtanReduced * ((q11EdgeS001G033082E2AtanIndex : Rat) / 4)) = q11EdgeS001G033082E2AtanRatio := by
  have hBridge1 : q11EdgeS001G033082E2AtanReduced = N3.frac (646164594050000000000) (1997760753100257678329) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS001G033082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS001G033082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS001G033082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G033082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1997760753100257678329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7991043012401030713316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((646164594050000000000 : Int) * 4 - (1 : Int) * 1997760753100257678329) * (7991043012401030713316 : Int) = (586897623099742321671 : Int) * 1997760753100257678329 * 4 := rfl
  have hBridge16 : (q11EdgeS001G033082E2AtanReduced - ((q11EdgeS001G033082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (586897623099742321671) (7991043012401030713316) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1997760753100257678329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1997760753100257678329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (646164594050000000000 : Int) * (1 : Int) * (1997760753100257678329 : Int) = (161541148512500000000 : Int) * 1997760753100257678329 * 4 := rfl
  have hBridge22 : (q11EdgeS001G033082E2AtanReduced * ((q11EdgeS001G033082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (161541148512500000000) (1997760753100257678329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1997760753100257678329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1997760753100257678329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1997760753100257678329 + (161541148512500000000 : Int) * 1) * (1997760753100257678329 : Int) = (2159301901612757678329 : Int) * 1 * 1997760753100257678329 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G033082E2AtanReduced * ((q11EdgeS001G033082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2159301901612757678329) (1997760753100257678329) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7991043012401030713316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1997760753100257678329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8637207606451030713316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2159301901612757678329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (586897623099742321671 : Int) * 1997760753100257678329 * (8637207606451030713316 : Int) = (586897623099742321671 : Int) * 7991043012401030713316 * (2159301901612757678329 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G033082E2AtanReduced - ((q11EdgeS001G033082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G033082E2AtanReduced * ((q11EdgeS001G033082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (586897623099742321671) (8637207606451030713316) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G033082E2AtanRatio = N3.frac (586897623099742321671) (8637207606451030713316) := rfl
  have hInt35 : (8637207606451030713316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8637207606451030713316 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (586897623099742321671 : Int) * 8637207606451030713316 = (586897623099742321671 : Int) * 8637207606451030713316 := rfl
  have hBridge38 : ((q11EdgeS001G033082E2AtanReduced - ((q11EdgeS001G033082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G033082E2AtanReduced * ((q11EdgeS001G033082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G033082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G033082E2AtanDown_exact : rdn q11EdgeS001G033082E2AtanRatio = q11EdgeS001G033082E2AtanDown := by
  have hBridge1 : q11EdgeS001G033082E2AtanRatio = N3.frac (586897623099742321671) (8637207606451030713316) := rfl
  have hInt2 : 0 < (8637207606451030713316 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (74711734430 : Int) * 8637207606451030713316 ≤ (586897623099742321671 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2317657453600153663816 rfl
  have hInt4 : (586897623099742321671 : Int) * 1099511627776 < ((74711734430 : Int)+1) * 8637207606451030713316 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6319550152850877049499 rfl
  have hBridge5 : (rdn q11EdgeS001G033082E2AtanRatio) = N3.frac (74711734430) 1099511627776 := root129_rdn_cert (74711734430 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G033082E2AtanDown = N3.frac (37355867215) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (74711734430 : Int) * 549755813888 = (37355867215 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G033082E2AtanRatio) = q11EdgeS001G033082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G033082E2AtanUp_exact : rup q11EdgeS001G033082E2AtanRatio = q11EdgeS001G033082E2AtanUp := by
  have hBridge1 : q11EdgeS001G033082E2AtanRatio = N3.frac (586897623099742321671) (8637207606451030713316) := rfl
  have hInt2 : 0 < (8637207606451030713316 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((74711734431 : Int)-1) * 8637207606451030713316 < (586897623099742321671 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2317657453600153663815 rfl
  have hInt4 : (586897623099742321671 : Int) * 1099511627776 ≤ (74711734431 : Int) * 8637207606451030713316 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6319550152850877049500 rfl
  have hBridge5 : (rup q11EdgeS001G033082E2AtanRatio) = N3.frac (74711734431) 1099511627776 := root129_rup_cert (74711734431 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G033082E2AtanUp = N3.frac (74711734431) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (74711734431 : Int) * 1099511627776 = (74711734431 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G033082E2AtanRatio) = q11EdgeS001G033082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G033082E2AtanH0 : Rat := ((1744875601814365566439400073717718904804319698989035642651104233864207839986408840456043820647087037011075419319183012257 : Rat) / (693 * 2 ^ 390))
def q11EdgeS001G033082E2AtanH1 : Rat := ((1922072607522792722030387730208263686739216325388643847872135651224356450451762214059279484946111 : Rat) / (693 * 2 ^ 312))
def q11EdgeS001G033082E2AtanH2 : Rat := ((19068770555190360925691618063019554714004044148375320178623255842534209637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G033082E2AtanH3 : Rat := ((9010689145828763144701267915629773513312889146239 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G033082E2AtanH4 : Rat := ((3311986856601767823735959 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G033082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G033082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G033082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G033082E2AtanP1 : Rat := ((1395460815384711856225 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G033082E2AtanP2 : Rat := ((1947310887274164866003805859070085071250625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G033082E2AtanP3 : Rat := ((2717396038563132818448432413286718605604113411888864325941390625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G033082E2AtanP4 : Rat := ((3792019691696495225879381039354013532208969537008067459885781582035955182901562890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G033082E2AtanP5 : Rat := ((5291614890929674894983561054547406134781309701303331974324045038672563137745258449230288000480920400390625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G033082E2AtanP6 : Rat := ((7384241230398607223756205665565890535133477373918824388730796109382318880815179292649022555031574593035586460790122558837890625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G033082E2AtanH6_exact : hsum (-q11EdgeS001G033082E2AtanDown ^ 2) 6 0 = q11EdgeS001G033082E2AtanH6 := by
  have hBridge1 : q11EdgeS001G033082E2AtanDown = N3.frac (37355867215) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37355867215 : Int) * (37355867215 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1395460815384711856225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G033082E2AtanDown * q11EdgeS001G033082E2AtanDown) = N3.frac (1395460815384711856225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082E2AtanDown ^ 2) = (q11EdgeS001G033082E2AtanDown * q11EdgeS001G033082E2AtanDown) := pow_two q11EdgeS001G033082E2AtanDown
  have hBridge8 : (q11EdgeS001G033082E2AtanDown ^ 2) = N3.frac (1395460815384711856225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082E2AtanDown ^ 2)) = N3.frac (-1395460815384711856225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1395460815384711856225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G033082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G033082E2AtanH5_exact : hsum (-q11EdgeS001G033082E2AtanDown ^ 2) 5 1 = q11EdgeS001G033082E2AtanH5 := by
  have hBridge1 : q11EdgeS001G033082E2AtanDown = N3.frac (37355867215) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37355867215 : Int) * (37355867215 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1395460815384711856225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G033082E2AtanDown * q11EdgeS001G033082E2AtanDown) = N3.frac (1395460815384711856225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082E2AtanDown ^ 2) = (q11EdgeS001G033082E2AtanDown * q11EdgeS001G033082E2AtanDown) := pow_two q11EdgeS001G033082E2AtanDown
  have hBridge8 : (q11EdgeS001G033082E2AtanDown ^ 2) = N3.frac (1395460815384711856225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082E2AtanDown ^ 2)) = N3.frac (-1395460815384711856225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1395460815384711856225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1395460815384711856225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G033082E2AtanDown ^ 2)) * q11EdgeS001G033082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G033082E2AtanDown ^ 2)) * q11EdgeS001G033082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G033082E2AtanDown ^ 2)) * q11EdgeS001G033082E2AtanH6)) = q11EdgeS001G033082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082E2AtanDown ^ 2) 5 0 q11EdgeS001G033082E2AtanH6 q11EdgeS001G033082E2AtanH5 q11EdgeS001G033082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f7c5fc09801a9b19 : q11EdgeS001G033082E2AtanH4 = N3.frac (3311986856601767823735959) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G033082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082E2AtanH4_exact : hsum (-q11EdgeS001G033082E2AtanDown ^ 2) 4 2 = q11EdgeS001G033082E2AtanH4 := by
  have hBridge1 : q11EdgeS001G033082E2AtanDown = N3.frac (37355867215) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37355867215 : Int) * (37355867215 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1395460815384711856225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G033082E2AtanDown * q11EdgeS001G033082E2AtanDown) = N3.frac (1395460815384711856225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082E2AtanDown ^ 2) = (q11EdgeS001G033082E2AtanDown * q11EdgeS001G033082E2AtanDown) := pow_two q11EdgeS001G033082E2AtanDown
  have hBridge8 : (q11EdgeS001G033082E2AtanDown ^ 2) = N3.frac (1395460815384711856225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082E2AtanDown ^ 2)) = N3.frac (-1395460815384711856225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1395460815384711856225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082E2AtanH4 = N3.frac (3311986856601767823735959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f7c5fc09801a9b19
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1395460815384711856225 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1395460815384711856225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G033082E2AtanDown ^ 2)) * q11EdgeS001G033082E2AtanH5) = N3.frac (-1395460815384711856225) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1395460815384711856225 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3311986856601767823735959 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G033082E2AtanDown ^ 2)) * q11EdgeS001G033082E2AtanH5)) = N3.frac (3311986856601767823735959) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3311986856601767823735959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3311986856601767823735959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G033082E2AtanDown ^ 2)) * q11EdgeS001G033082E2AtanH5)) = q11EdgeS001G033082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082E2AtanDown ^ 2) 4 1 q11EdgeS001G033082E2AtanH5 q11EdgeS001G033082E2AtanH4 q11EdgeS001G033082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_048d720e944a50f7 : q11EdgeS001G033082E2AtanH3 = N3.frac (9010689145828763144701267915629773513312889146239) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G033082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082E2AtanH3_exact : hsum (-q11EdgeS001G033082E2AtanDown ^ 2) 3 3 = q11EdgeS001G033082E2AtanH3 := by
  have hBridge1 : q11EdgeS001G033082E2AtanDown = N3.frac (37355867215) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37355867215 : Int) * (37355867215 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1395460815384711856225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G033082E2AtanDown * q11EdgeS001G033082E2AtanDown) = N3.frac (1395460815384711856225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082E2AtanDown ^ 2) = (q11EdgeS001G033082E2AtanDown * q11EdgeS001G033082E2AtanDown) := pow_two q11EdgeS001G033082E2AtanDown
  have hBridge8 : (q11EdgeS001G033082E2AtanDown ^ 2) = N3.frac (1395460815384711856225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082E2AtanDown ^ 2)) = N3.frac (-1395460815384711856225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1395460815384711856225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082E2AtanH3 = N3.frac (9010689145828763144701267915629773513312889146239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_048d720e944a50f7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082E2AtanH4 = N3.frac (3311986856601767823735959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f7c5fc09801a9b19
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1395460815384711856225 : Int) * (3311986856601767823735959 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-4621747879456951669147426686032524401170494775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082E2AtanDown ^ 2)) * q11EdgeS001G033082E2AtanH4) = N3.frac (-4621747879456951669147426686032524401170494775) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-4621747879456951669147426686032524401170494775 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9010689145828763144701267915629773513312889146239 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G033082E2AtanDown ^ 2)) * q11EdgeS001G033082E2AtanH4)) = N3.frac (9010689145828763144701267915629773513312889146239) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9010689145828763144701267915629773513312889146239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9010689145828763144701267915629773513312889146239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G033082E2AtanDown ^ 2)) * q11EdgeS001G033082E2AtanH4)) = q11EdgeS001G033082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082E2AtanDown ^ 2) 3 2 q11EdgeS001G033082E2AtanH4 q11EdgeS001G033082E2AtanH3 q11EdgeS001G033082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1398ecbbb1d29b28 : q11EdgeS001G033082E2AtanH2 = N3.frac (19068770555190360925691618063019554714004044148375320178623255842534209637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G033082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082E2AtanH2_exact : hsum (-q11EdgeS001G033082E2AtanDown ^ 2) 2 4 = q11EdgeS001G033082E2AtanH2 := by
  have hBridge1 : q11EdgeS001G033082E2AtanDown = N3.frac (37355867215) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37355867215 : Int) * (37355867215 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1395460815384711856225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G033082E2AtanDown * q11EdgeS001G033082E2AtanDown) = N3.frac (1395460815384711856225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082E2AtanDown ^ 2) = (q11EdgeS001G033082E2AtanDown * q11EdgeS001G033082E2AtanDown) := pow_two q11EdgeS001G033082E2AtanDown
  have hBridge8 : (q11EdgeS001G033082E2AtanDown ^ 2) = N3.frac (1395460815384711856225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082E2AtanDown ^ 2)) = N3.frac (-1395460815384711856225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1395460815384711856225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082E2AtanH2 = N3.frac (19068770555190360925691618063019554714004044148375320178623255842534209637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1398ecbbb1d29b28
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082E2AtanH3 = N3.frac (9010689145828763144701267915629773513312889146239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_048d720e944a50f7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1395460815384711856225 : Int) * (9010689145828763144701267915629773513312889146239 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-12574063622616378615505037442471968038085984496198270457452261167487775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082E2AtanDown ^ 2)) * q11EdgeS001G033082E2AtanH3) = N3.frac (-12574063622616378615505037442471968038085984496198270457452261167487775) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-12574063622616378615505037442471968038085984496198270457452261167487775 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19068770555190360925691618063019554714004044148375320178623255842534209637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G033082E2AtanDown ^ 2)) * q11EdgeS001G033082E2AtanH3)) = N3.frac (19068770555190360925691618063019554714004044148375320178623255842534209637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19068770555190360925691618063019554714004044148375320178623255842534209637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19068770555190360925691618063019554714004044148375320178623255842534209637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G033082E2AtanDown ^ 2)) * q11EdgeS001G033082E2AtanH3)) = q11EdgeS001G033082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082E2AtanDown ^ 2) 2 3 q11EdgeS001G033082E2AtanH3 q11EdgeS001G033082E2AtanH2 q11EdgeS001G033082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5a9d22bc0d5d69d3 : q11EdgeS001G033082E2AtanH1 = N3.frac (1922072607522792722030387730208263686739216325388643847872135651224356450451762214059279484946111) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G033082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082E2AtanH1_exact : hsum (-q11EdgeS001G033082E2AtanDown ^ 2) 1 5 = q11EdgeS001G033082E2AtanH1 := by
  have hBridge1 : q11EdgeS001G033082E2AtanDown = N3.frac (37355867215) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37355867215 : Int) * (37355867215 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1395460815384711856225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G033082E2AtanDown * q11EdgeS001G033082E2AtanDown) = N3.frac (1395460815384711856225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082E2AtanDown ^ 2) = (q11EdgeS001G033082E2AtanDown * q11EdgeS001G033082E2AtanDown) := pow_two q11EdgeS001G033082E2AtanDown
  have hBridge8 : (q11EdgeS001G033082E2AtanDown ^ 2) = N3.frac (1395460815384711856225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082E2AtanDown ^ 2)) = N3.frac (-1395460815384711856225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1395460815384711856225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082E2AtanH1 = N3.frac (1922072607522792722030387730208263686739216325388643847872135651224356450451762214059279484946111) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5a9d22bc0d5d69d3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082E2AtanH2 = N3.frac (19068770555190360925691618063019554714004044148375320178623255842534209637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1398ecbbb1d29b28
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1395460815384711856225 : Int) * (19068770555190360925691618063019554714004044148375320178623255842534209637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-5321944421465985130745137468168104171817833456617050009765174583974630233112657250502710688065 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082E2AtanDown ^ 2)) * q11EdgeS001G033082E2AtanH2) = N3.frac (-5321944421465985130745137468168104171817833456617050009765174583974630233112657250502710688065) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-5321944421465985130745137468168104171817833456617050009765174583974630233112657250502710688065 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1922072607522792722030387730208263686739216325388643847872135651224356450451762214059279484946111 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G033082E2AtanDown ^ 2)) * q11EdgeS001G033082E2AtanH2)) = N3.frac (1922072607522792722030387730208263686739216325388643847872135651224356450451762214059279484946111) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1922072607522792722030387730208263686739216325388643847872135651224356450451762214059279484946111 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1922072607522792722030387730208263686739216325388643847872135651224356450451762214059279484946111 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G033082E2AtanDown ^ 2)) * q11EdgeS001G033082E2AtanH2)) = q11EdgeS001G033082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082E2AtanDown ^ 2) 1 4 q11EdgeS001G033082E2AtanH2 q11EdgeS001G033082E2AtanH1 q11EdgeS001G033082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a2bcacf9960968b2 : q11EdgeS001G033082E2AtanH0 = N3.frac (1744875601814365566439400073717718904804319698989035642651104233864207839986408840456043820647087037011075419319183012257) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G033082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082E2AtanH0_exact : hsum (-q11EdgeS001G033082E2AtanDown ^ 2) 0 6 = q11EdgeS001G033082E2AtanH0 := by
  have hBridge1 : q11EdgeS001G033082E2AtanDown = N3.frac (37355867215) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37355867215 : Int) * (37355867215 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1395460815384711856225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G033082E2AtanDown * q11EdgeS001G033082E2AtanDown) = N3.frac (1395460815384711856225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082E2AtanDown ^ 2) = (q11EdgeS001G033082E2AtanDown * q11EdgeS001G033082E2AtanDown) := pow_two q11EdgeS001G033082E2AtanDown
  have hBridge8 : (q11EdgeS001G033082E2AtanDown ^ 2) = N3.frac (1395460815384711856225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082E2AtanDown ^ 2)) = N3.frac (-1395460815384711856225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1395460815384711856225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082E2AtanH0 = N3.frac (1744875601814365566439400073717718904804319698989035642651104233864207839986408840456043820647087037011075419319183012257) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a2bcacf9960968b2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082E2AtanH1 = N3.frac (1922072607522792722030387730208263686739216325388643847872135651224356450451762214059279484946111) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5a9d22bc0d5d69d3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1395460815384711856225 : Int) * (1922072607522792722030387730208263686739216325388643847872135651224356450451762214059279484946111 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-2682177008122375583599912803850654678576897134647847965738475200898412023035444581401716289568741489980145306904890975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082E2AtanDown ^ 2)) * q11EdgeS001G033082E2AtanH1) = N3.frac (-2682177008122375583599912803850654678576897134647847965738475200898412023035444581401716289568741489980145306904890975) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-2682177008122375583599912803850654678576897134647847965738475200898412023035444581401716289568741489980145306904890975 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1744875601814365566439400073717718904804319698989035642651104233864207839986408840456043820647087037011075419319183012257 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G033082E2AtanDown ^ 2)) * q11EdgeS001G033082E2AtanH1)) = N3.frac (1744875601814365566439400073717718904804319698989035642651104233864207839986408840456043820647087037011075419319183012257) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1744875601814365566439400073717718904804319698989035642651104233864207839986408840456043820647087037011075419319183012257 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1744875601814365566439400073717718904804319698989035642651104233864207839986408840456043820647087037011075419319183012257 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G033082E2AtanDown ^ 2)) * q11EdgeS001G033082E2AtanH1)) = q11EdgeS001G033082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082E2AtanDown ^ 2) 0 5 q11EdgeS001G033082E2AtanH1 q11EdgeS001G033082E2AtanH0 q11EdgeS001G033082E2AtanH1_exact hBridge33
theorem q11EdgeS001G033082E2AtanP0_exact : (q11EdgeS001G033082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G033082E2AtanP0 := by
  have hBridge1 : q11EdgeS001G033082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G033082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_43d0c96de7c201cf : q11EdgeS001G033082E2AtanP1 = N3.frac (1395460815384711856225) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G033082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082E2AtanP1_exact : (q11EdgeS001G033082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G033082E2AtanP1 := by
  have hBridge1 : q11EdgeS001G033082E2AtanP1 = N3.frac (1395460815384711856225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_43d0c96de7c201cf
  have hBridge2 : q11EdgeS001G033082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G033082E2AtanDown = N3.frac (37355867215) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37355867215 : Int) * (37355867215 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1395460815384711856225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G033082E2AtanDown * q11EdgeS001G033082E2AtanDown) = N3.frac (1395460815384711856225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082E2AtanDown ^ 2) = (q11EdgeS001G033082E2AtanDown * q11EdgeS001G033082E2AtanDown) := pow_two q11EdgeS001G033082E2AtanDown
  have hBridge10 : (q11EdgeS001G033082E2AtanDown ^ 2) = N3.frac (1395460815384711856225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1395460815384711856225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1395460815384711856225 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082E2AtanP0 * (q11EdgeS001G033082E2AtanDown ^ 2)) = N3.frac (1395460815384711856225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1395460815384711856225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1395460815384711856225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082E2AtanP0 * (q11EdgeS001G033082E2AtanDown ^ 2)) = q11EdgeS001G033082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082E2AtanDown ^ 2) 0 q11EdgeS001G033082E2AtanP0 q11EdgeS001G033082E2AtanP1 q11EdgeS001G033082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6fe0c9cf1494bd14 : q11EdgeS001G033082E2AtanP2 = N3.frac (1947310887274164866003805859070085071250625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G033082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082E2AtanP2_exact : (q11EdgeS001G033082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G033082E2AtanP2 := by
  have hBridge1 : q11EdgeS001G033082E2AtanP2 = N3.frac (1947310887274164866003805859070085071250625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6fe0c9cf1494bd14
  have hBridge2 : q11EdgeS001G033082E2AtanP1 = N3.frac (1395460815384711856225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_43d0c96de7c201cf
  have hBridge3 : q11EdgeS001G033082E2AtanDown = N3.frac (37355867215) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37355867215 : Int) * (37355867215 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1395460815384711856225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G033082E2AtanDown * q11EdgeS001G033082E2AtanDown) = N3.frac (1395460815384711856225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082E2AtanDown ^ 2) = (q11EdgeS001G033082E2AtanDown * q11EdgeS001G033082E2AtanDown) := pow_two q11EdgeS001G033082E2AtanDown
  have hBridge10 : (q11EdgeS001G033082E2AtanDown ^ 2) = N3.frac (1395460815384711856225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1395460815384711856225 : Int) * (1395460815384711856225 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1947310887274164866003805859070085071250625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082E2AtanP1 * (q11EdgeS001G033082E2AtanDown ^ 2)) = N3.frac (1947310887274164866003805859070085071250625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1947310887274164866003805859070085071250625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1947310887274164866003805859070085071250625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082E2AtanP1 * (q11EdgeS001G033082E2AtanDown ^ 2)) = q11EdgeS001G033082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082E2AtanDown ^ 2) 1 q11EdgeS001G033082E2AtanP1 q11EdgeS001G033082E2AtanP2 q11EdgeS001G033082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b70ddf29a6754afe : q11EdgeS001G033082E2AtanP3 = N3.frac (2717396038563132818448432413286718605604113411888864325941390625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G033082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082E2AtanP3_exact : (q11EdgeS001G033082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G033082E2AtanP3 := by
  have hBridge1 : q11EdgeS001G033082E2AtanP3 = N3.frac (2717396038563132818448432413286718605604113411888864325941390625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b70ddf29a6754afe
  have hBridge2 : q11EdgeS001G033082E2AtanP2 = N3.frac (1947310887274164866003805859070085071250625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6fe0c9cf1494bd14
  have hBridge3 : q11EdgeS001G033082E2AtanDown = N3.frac (37355867215) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37355867215 : Int) * (37355867215 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1395460815384711856225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G033082E2AtanDown * q11EdgeS001G033082E2AtanDown) = N3.frac (1395460815384711856225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082E2AtanDown ^ 2) = (q11EdgeS001G033082E2AtanDown * q11EdgeS001G033082E2AtanDown) := pow_two q11EdgeS001G033082E2AtanDown
  have hBridge10 : (q11EdgeS001G033082E2AtanDown ^ 2) = N3.frac (1395460815384711856225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1947310887274164866003805859070085071250625 : Int) * (1395460815384711856225 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (2717396038563132818448432413286718605604113411888864325941390625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082E2AtanP2 * (q11EdgeS001G033082E2AtanDown ^ 2)) = N3.frac (2717396038563132818448432413286718605604113411888864325941390625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2717396038563132818448432413286718605604113411888864325941390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (2717396038563132818448432413286718605604113411888864325941390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082E2AtanP2 * (q11EdgeS001G033082E2AtanDown ^ 2)) = q11EdgeS001G033082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082E2AtanDown ^ 2) 2 q11EdgeS001G033082E2AtanP2 q11EdgeS001G033082E2AtanP3 q11EdgeS001G033082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e452e71d94b363c7 : q11EdgeS001G033082E2AtanP4 = N3.frac (3792019691696495225879381039354013532208969537008067459885781582035955182901562890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G033082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082E2AtanP4_exact : (q11EdgeS001G033082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G033082E2AtanP4 := by
  have hBridge1 : q11EdgeS001G033082E2AtanP4 = N3.frac (3792019691696495225879381039354013532208969537008067459885781582035955182901562890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e452e71d94b363c7
  have hBridge2 : q11EdgeS001G033082E2AtanP3 = N3.frac (2717396038563132818448432413286718605604113411888864325941390625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b70ddf29a6754afe
  have hBridge3 : q11EdgeS001G033082E2AtanDown = N3.frac (37355867215) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37355867215 : Int) * (37355867215 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1395460815384711856225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G033082E2AtanDown * q11EdgeS001G033082E2AtanDown) = N3.frac (1395460815384711856225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082E2AtanDown ^ 2) = (q11EdgeS001G033082E2AtanDown * q11EdgeS001G033082E2AtanDown) := pow_two q11EdgeS001G033082E2AtanDown
  have hBridge10 : (q11EdgeS001G033082E2AtanDown ^ 2) = N3.frac (1395460815384711856225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2717396038563132818448432413286718605604113411888864325941390625 : Int) * (1395460815384711856225 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (3792019691696495225879381039354013532208969537008067459885781582035955182901562890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082E2AtanP3 * (q11EdgeS001G033082E2AtanDown ^ 2)) = N3.frac (3792019691696495225879381039354013532208969537008067459885781582035955182901562890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3792019691696495225879381039354013532208969537008067459885781582035955182901562890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (3792019691696495225879381039354013532208969537008067459885781582035955182901562890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082E2AtanP3 * (q11EdgeS001G033082E2AtanDown ^ 2)) = q11EdgeS001G033082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082E2AtanDown ^ 2) 3 q11EdgeS001G033082E2AtanP3 q11EdgeS001G033082E2AtanP4 q11EdgeS001G033082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e49ee1e43fb1b18e : q11EdgeS001G033082E2AtanP5 = N3.frac (5291614890929674894983561054547406134781309701303331974324045038672563137745258449230288000480920400390625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G033082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082E2AtanP5_exact : (q11EdgeS001G033082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G033082E2AtanP5 := by
  have hBridge1 : q11EdgeS001G033082E2AtanP5 = N3.frac (5291614890929674894983561054547406134781309701303331974324045038672563137745258449230288000480920400390625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e49ee1e43fb1b18e
  have hBridge2 : q11EdgeS001G033082E2AtanP4 = N3.frac (3792019691696495225879381039354013532208969537008067459885781582035955182901562890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e452e71d94b363c7
  have hBridge3 : q11EdgeS001G033082E2AtanDown = N3.frac (37355867215) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37355867215 : Int) * (37355867215 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1395460815384711856225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G033082E2AtanDown * q11EdgeS001G033082E2AtanDown) = N3.frac (1395460815384711856225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082E2AtanDown ^ 2) = (q11EdgeS001G033082E2AtanDown * q11EdgeS001G033082E2AtanDown) := pow_two q11EdgeS001G033082E2AtanDown
  have hBridge10 : (q11EdgeS001G033082E2AtanDown ^ 2) = N3.frac (1395460815384711856225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3792019691696495225879381039354013532208969537008067459885781582035955182901562890625 : Int) * (1395460815384711856225 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (5291614890929674894983561054547406134781309701303331974324045038672563137745258449230288000480920400390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082E2AtanP4 * (q11EdgeS001G033082E2AtanDown ^ 2)) = N3.frac (5291614890929674894983561054547406134781309701303331974324045038672563137745258449230288000480920400390625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5291614890929674894983561054547406134781309701303331974324045038672563137745258449230288000480920400390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (5291614890929674894983561054547406134781309701303331974324045038672563137745258449230288000480920400390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082E2AtanP4 * (q11EdgeS001G033082E2AtanDown ^ 2)) = q11EdgeS001G033082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082E2AtanDown ^ 2) 4 q11EdgeS001G033082E2AtanP4 q11EdgeS001G033082E2AtanP5 q11EdgeS001G033082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b3328bf35dbea592 : q11EdgeS001G033082E2AtanP6 = N3.frac (7384241230398607223756205665565890535133477373918824388730796109382318880815179292649022555031574593035586460790122558837890625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G033082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082E2AtanP6_exact : (q11EdgeS001G033082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G033082E2AtanP6 := by
  have hBridge1 : q11EdgeS001G033082E2AtanP6 = N3.frac (7384241230398607223756205665565890535133477373918824388730796109382318880815179292649022555031574593035586460790122558837890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b3328bf35dbea592
  have hBridge2 : q11EdgeS001G033082E2AtanP5 = N3.frac (5291614890929674894983561054547406134781309701303331974324045038672563137745258449230288000480920400390625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e49ee1e43fb1b18e
  have hBridge3 : q11EdgeS001G033082E2AtanDown = N3.frac (37355867215) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37355867215 : Int) * (37355867215 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1395460815384711856225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G033082E2AtanDown * q11EdgeS001G033082E2AtanDown) = N3.frac (1395460815384711856225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082E2AtanDown ^ 2) = (q11EdgeS001G033082E2AtanDown * q11EdgeS001G033082E2AtanDown) := pow_two q11EdgeS001G033082E2AtanDown
  have hBridge10 : (q11EdgeS001G033082E2AtanDown ^ 2) = N3.frac (1395460815384711856225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5291614890929674894983561054547406134781309701303331974324045038672563137745258449230288000480920400390625 : Int) * (1395460815384711856225 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (7384241230398607223756205665565890535133477373918824388730796109382318880815179292649022555031574593035586460790122558837890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082E2AtanP5 * (q11EdgeS001G033082E2AtanDown ^ 2)) = N3.frac (7384241230398607223756205665565890535133477373918824388730796109382318880815179292649022555031574593035586460790122558837890625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7384241230398607223756205665565890535133477373918824388730796109382318880815179292649022555031574593035586460790122558837890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (7384241230398607223756205665565890535133477373918824388730796109382318880815179292649022555031574593035586460790122558837890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082E2AtanP5 * (q11EdgeS001G033082E2AtanDown ^ 2)) = q11EdgeS001G033082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082E2AtanDown ^ 2) 5 q11EdgeS001G033082E2AtanP5 q11EdgeS001G033082E2AtanP6 q11EdgeS001G033082E2AtanP5_exact hBridge19
def q11EdgeS001G033082E2AtanSeries : QI := ⟨((256098070930850279651937776928068830946649256849740452424718769857996989764353465693288054451318383670912614209070811393308392112750447292311137161550384485 : Rat) / (9009 * 2 ^ 507)), ((256098070934283747017881537103118495392069193719202098386084162359649610226677883811949822359354362815478403923617100340981694118239764000815994112517714587 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS001G033082E2AtanShifted : QI := ⟨((563060368162369858406751378251579709153771837158255022790513189696266120863376991629080384615877474341987502376686540101761640641149043494756280808157773408634585115408297 : Rat) / (4295825958251953125 * 2 ^ 507)), ((563060368164007063231911020484285287015938640670834905029148845537621408872338140336502332890117617969722304175296221712311100369694921433271800306319152158262873287411799 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS001G033082E2AtanPositive : QI := ⟨((2264255669245721565915179876471940110558455013373589723619262083011282052331849073116696635334966287241053675560769829851437583158104406619353171859039117390502375703328681 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2264255669247358770749339145165380656104627195907995729137414257466163332372199068239883375287615156779720905417779191195804284749841565282881520417326802752074461697919063 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS001G033082E2AtanValue : QI := ⟨((1383154871735 : Rat) / 1099511627776), ((1383154871737 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_708ee93ca91ded4b : q11EdgeS001G033082E2AtanSeries.lo = N3.frac (256098070930850279651937776928068830946649256849740452424718769857996989764353465693288054451318383670912614209070811393308392112750447292311137161550384485) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G033082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a7a44ab4bae5bbea : q11EdgeS001G033082E2AtanSeries.hi = N3.frac (256098070934283747017881537103118495392069193719202098386084162359649610226677883811949822359354362815478403923617100340981694118239764000815994112517714587) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G033082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082E2AtanSeries_exact : atser q11EdgeS001G033082E2AtanRatio = q11EdgeS001G033082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G033082E2AtanRatio q11EdgeS001G033082E2AtanDown q11EdgeS001G033082E2AtanUp q11EdgeS001G033082E2AtanH0 q11EdgeS001G033082E2AtanP6 q11EdgeS001G033082E2AtanSeries
    q11EdgeS001G033082E2AtanDown_exact q11EdgeS001G033082E2AtanUp_exact q11EdgeS001G033082E2AtanH0_exact q11EdgeS001G033082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082E2AtanDown = N3.frac (37355867215) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G033082E2AtanUp = N3.frac (74711734431) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G033082E2AtanH0 = N3.frac (1744875601814365566439400073717718904804319698989035642651104233864207839986408840456043820647087037011075419319183012257) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a2bcacf9960968b2
  have hBridge7 : q11EdgeS001G033082E2AtanP6 = N3.frac (7384241230398607223756205665565890535133477373918824388730796109382318880815179292649022555031574593035586460790122558837890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b3328bf35dbea592
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (37355867215 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37355867215 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G033082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (37355867215 : Int) * (1744875601814365566439400073717718904804319698989035642651104233864207839986408840456043820647087037011075419319183012257 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (65181341288070653179378489498060318800565392233843185207776840333355654411694256048778093008313858731133523848437846308156209454255 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G033082E2AtanDown * q11EdgeS001G033082E2AtanH0) = N3.frac (65181341288070653179378489498060318800565392233843185207776840333355654411694256048778093008313858731133523848437846308156209454255) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (37355867215 : Int) * (7384241230398607223756205665565890535133477373918824388730796109382318880815179292649022555031574593035586460790122558837890625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (275844734886298592971576612375110104663671473081318508054331161843324519780519248612614512165299530629805031598927622291524266898193359375 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G033082E2AtanDown * q11EdgeS001G033082E2AtanP6) = N3.frac (275844734886298592971576612375110104663671473081318508054331161843324519780519248612614512165299530629805031598927622291524266898193359375) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (275844734886298592971576612375110104663671473081318508054331161843324519780519248612614512165299530629805031598927622291524266898193359375 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (275844734886298592971576612375110104663671473081318508054331161843324519780519248612614512165299530629805031598927622291524266898193359375 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G033082E2AtanDown * q11EdgeS001G033082E2AtanP6) / (13 : Rat)) = N3.frac (275844734886298592971576612375110104663671473081318508054331161843324519780519248612614512165299530629805031598927622291524266898193359375) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((65181341288070653179378489498060318800565392233843185207776840333355654411694256048778093008313858731133523848437846308156209454255 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (275844734886298592971576612375110104663671473081318508054331161843324519780519248612614512165299530629805031598927622291524266898193359375 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (256098070930850279651937776928068830946649256849740452424718769857996989764353465693288054451318383670912614209070811393308392112750447292311137161550384485 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G033082E2AtanDown * q11EdgeS001G033082E2AtanH0) - ((q11EdgeS001G033082E2AtanDown * q11EdgeS001G033082E2AtanP6) / (13 : Rat))) = N3.frac (256098070930850279651937776928068830946649256849740452424718769857996989764353465693288054451318383670912614209070811393308392112750447292311137161550384485) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((65181341288070653179378489498060318800565392233843185207776840333355654411694256048778093008313858731133523848437846308156209454255 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (275844734886298592971576612375110104663671473081318508054331161843324519780519248612614512165299530629805031598927622291524266898193359375 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (256098070930850661972740329337918689551834008752345516273380460565449153067343780541072470250996960754626475314220264303082188226434943344945058057546478235 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G033082E2AtanDown * q11EdgeS001G033082E2AtanH0) + ((q11EdgeS001G033082E2AtanDown * q11EdgeS001G033082E2AtanP6) / (13 : Rat))) = N3.frac (256098070930850661972740329337918689551834008752345516273380460565449153067343780541072470250996960754626475314220264303082188226434943344945058057546478235) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((74711734431 : Int) * 549755813888 - (37355867215 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G033082E2AtanUp - q11EdgeS001G033082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((256098070930850661972740329337918689551834008752345516273380460565449153067343780541072470250996960754626475314220264303082188226434943344945058057546478235 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (256098070934283747017881537103118495392069193719202098386084162359649610226677883811949822359354362815478403923617100340981694118239764000815994112517714587 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G033082E2AtanDown * q11EdgeS001G033082E2AtanH0) + ((q11EdgeS001G033082E2AtanDown * q11EdgeS001G033082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G033082E2AtanUp - q11EdgeS001G033082E2AtanDown)) = N3.frac (256098070934283747017881537103118495392069193719202098386084162359649610226677883811949822359354362815478403923617100340981694118239764000815994112517714587) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G033082E2AtanSeries.lo = N3.frac (256098070930850279651937776928068830946649256849740452424718769857996989764353465693288054451318383670912614209070811393308392112750447292311137161550384485) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_708ee93ca91ded4b
  have hBridge52 : q11EdgeS001G033082E2AtanSeries.hi = N3.frac (256098070934283747017881537103118495392069193719202098386084162359649610226677883811949822359354362815478403923617100340981694118239764000815994112517714587) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a7a44ab4bae5bbea
  have hInt53 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (256098070930850279651937776928068830946649256849740452424718769857996989764353465693288054451318383670912614209070811393308392112750447292311137161550384485 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (256098070930850279651937776928068830946649256849740452424718769857996989764353465693288054451318383670912614209070811393308392112750447292311137161550384485 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G033082E2AtanDown * q11EdgeS001G033082E2AtanH0) - ((q11EdgeS001G033082E2AtanDown * q11EdgeS001G033082E2AtanP6) / (13 : Rat))) = q11EdgeS001G033082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (256098070934283747017881537103118495392069193719202098386084162359649610226677883811949822359354362815478403923617100340981694118239764000815994112517714587 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (256098070934283747017881537103118495392069193719202098386084162359649610226677883811949822359354362815478403923617100340981694118239764000815994112517714587 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G033082E2AtanDown * q11EdgeS001G033082E2AtanH0) + ((q11EdgeS001G033082E2AtanDown * q11EdgeS001G033082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G033082E2AtanUp - q11EdgeS001G033082E2AtanDown)) = q11EdgeS001G033082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_17baeeb2d7c33d49 : q11EdgeS001G033082E2AtanShifted.lo = N3.frac (563060368162369858406751378251579709153771837158255022790513189696266120863376991629080384615877474341987502376686540101761640641149043494756280808157773408634585115408297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G033082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c2dfe7e8b9ac06ef : q11EdgeS001G033082E2AtanShifted.hi = N3.frac (563060368164007063231911020484285287015938640670834905029148845537621408872338140336502332890117617969722304175296221712311100369694921433271800306319152158262873287411799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G033082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082E2AtanShifted_exact : atanS q11EdgeS001G033082E2AtanReduced = q11EdgeS001G033082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G033082E2AtanReduced q11EdgeS001G033082E2AtanRatio q11EdgeS001G033082E2AtanIndex q11EdgeS001G033082E2AtanSeries q11EdgeS001G033082E2AtanShifted
    q11EdgeS001G033082E2AtanIndex_exact q11EdgeS001G033082E2AtanRatio_exact q11EdgeS001G033082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS001G033082E2AtanSeries.lo = N3.frac (256098070930850279651937776928068830946649256849740452424718769857996989764353465693288054451318383670912614209070811393308392112750447292311137161550384485) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_708ee93ca91ded4b
  have hBridge9 : q11EdgeS001G033082E2AtanSeries.hi = N3.frac (256098070934283747017881537103118495392069193719202098386084162359649610226677883811949822359354362815478403923617100340981694118239764000815994112517714587) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a7a44ab4bae5bbea
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (256098070930850279651937776928068830946649256849740452424718769857996989764353465693288054451318383670912614209070811393308392112750447292311137161550384485 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (563060368162369858406751378251579709153771837158255022790513189696266120863376991629080384615877474341987502376686540101761640641149043494756280808157773408634585115408297 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS001G033082E2AtanSeries.lo) = N3.frac (563060368162369858406751378251579709153771837158255022790513189696266120863376991629080384615877474341987502376686540101761640641149043494756280808157773408634585115408297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (256098070934283747017881537103118495392069193719202098386084162359649610226677883811949822359354362815478403923617100340981694118239764000815994112517714587 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (563060368164007063231911020484285287015938640670834905029148845537621408872338140336502332890117617969722304175296221712311100369694921433271800306319152158262873287411799 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS001G033082E2AtanSeries.hi) = N3.frac (563060368164007063231911020484285287015938640670834905029148845537621408872338140336502332890117617969722304175296221712311100369694921433271800306319152158262873287411799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS001G033082E2AtanShifted.lo = N3.frac (563060368162369858406751378251579709153771837158255022790513189696266120863376991629080384615877474341987502376686540101761640641149043494756280808157773408634585115408297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_17baeeb2d7c33d49
  have hBridge21 : q11EdgeS001G033082E2AtanShifted.hi = N3.frac (563060368164007063231911020484285287015938640670834905029148845537621408872338140336502332890117617969722304175296221712311100369694921433271800306319152158262873287411799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c2dfe7e8b9ac06ef
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (563060368162369858406751378251579709153771837158255022790513189696266120863376991629080384615877474341987502376686540101761640641149043494756280808157773408634585115408297 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (563060368162369858406751378251579709153771837158255022790513189696266120863376991629080384615877474341987502376686540101761640641149043494756280808157773408634585115408297 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS001G033082E2AtanSeries.lo) = q11EdgeS001G033082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (563060368164007063231911020484285287015938640670834905029148845537621408872338140336502332890117617969722304175296221712311100369694921433271800306319152158262873287411799 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (563060368164007063231911020484285287015938640670834905029148845537621408872338140336502332890117617969722304175296221712311100369694921433271800306319152158262873287411799 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS001G033082E2AtanSeries.hi) = q11EdgeS001G033082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS001G033082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_126b62ae526734d5 : q11EdgeS001G033082E2AtanPositive.lo = N3.frac (2264255669245721565915179876471940110558455013373589723619262083011282052331849073116696635334966287241053675560769829851437583158104406619353171859039117390502375703328681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G033082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8bab6fb6ef0ebfd1 : q11EdgeS001G033082E2AtanPositive.hi = N3.frac (2264255669247358770749339145165380656104627195907995729137414257466163332372199068239883375287615156779720905417779191195804284749841565282881520417326802752074461697919063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G033082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082E2AtanPositive_exact : atanP q11EdgeS001G033082E2AtanMagnitude = q11EdgeS001G033082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G033082E2AtanMagnitude q11EdgeS001G033082E2AtanReduced q11EdgeS001G033082E2AtanShifted q11EdgeS001G033082E2AtanPositive
    q11EdgeS001G033082E2AtanReduced_exact q11EdgeS001G033082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082E2AtanMagnitude = N3.frac (1997760753100257678329) (646164594050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (646164594050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 646164594049999999999 rfl
  have hInt7 : (1 : Int) * 646164594050000000000 < (1997760753100257678329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1351596159050257678328 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G033082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G033082E2AtanShifted.lo = N3.frac (563060368162369858406751378251579709153771837158255022790513189696266120863376991629080384615877474341987502376686540101761640641149043494756280808157773408634585115408297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_17baeeb2d7c33d49
  have hBridge24 : q11EdgeS001G033082E2AtanShifted.hi = N3.frac (563060368164007063231911020484285287015938640670834905029148845537621408872338140336502332890117617969722304175296221712311100369694921433271800306319152158262873287411799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c2dfe7e8b9ac06ef
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (563060368164007063231911020484285287015938640670834905029148845537621408872338140336502332890117617969722304175296221712311100369694921433271800306319152158262873287411799 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2264255669245721565915179876471940110558455013373589723619262083011282052331849073116696635334966287241053675560769829851437583158104406619353171859039117390502375703328681 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G033082E2AtanShifted.hi) = N3.frac (2264255669245721565915179876471940110558455013373589723619262083011282052331849073116696635334966287241053675560769829851437583158104406619353171859039117390502375703328681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (563060368162369858406751378251579709153771837158255022790513189696266120863376991629080384615877474341987502376686540101761640641149043494756280808157773408634585115408297 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2264255669247358770749339145165380656104627195907995729137414257466163332372199068239883375287615156779720905417779191195804284749841565282881520417326802752074461697919063 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G033082E2AtanShifted.lo) = N3.frac (2264255669247358770749339145165380656104627195907995729137414257466163332372199068239883375287615156779720905417779191195804284749841565282881520417326802752074461697919063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G033082E2AtanPositive.lo = N3.frac (2264255669245721565915179876471940110558455013373589723619262083011282052331849073116696635334966287241053675560769829851437583158104406619353171859039117390502375703328681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_126b62ae526734d5
  have hBridge46 : q11EdgeS001G033082E2AtanPositive.hi = N3.frac (2264255669247358770749339145165380656104627195907995729137414257466163332372199068239883375287615156779720905417779191195804284749841565282881520417326802752074461697919063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8bab6fb6ef0ebfd1
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2264255669245721565915179876471940110558455013373589723619262083011282052331849073116696635334966287241053675560769829851437583158104406619353171859039117390502375703328681 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2264255669245721565915179876471940110558455013373589723619262083011282052331849073116696635334966287241053675560769829851437583158104406619353171859039117390502375703328681 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G033082E2AtanShifted.hi) = q11EdgeS001G033082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2264255669247358770749339145165380656104627195907995729137414257466163332372199068239883375287615156779720905417779191195804284749841565282881520417326802752074461697919063 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2264255669247358770749339145165380656104627195907995729137414257466163332372199068239883375287615156779720905417779191195804284749841565282881520417326802752074461697919063 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G033082E2AtanShifted.lo) = q11EdgeS001G033082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G033082E2AtanValue_exact : atanI q11EdgeS001G033082E2AtanArgument = q11EdgeS001G033082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G033082E2AtanArgument q11EdgeS001G033082E2AtanMagnitude q11EdgeS001G033082E2AtanPositive q11EdgeS001G033082E2AtanValue
    q11EdgeS001G033082E2AtanMagnitude_exact q11EdgeS001G033082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082E2AtanArgument = N3.frac (1997760753100257678329) (646164594050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (646164594050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 646164594049999999999 rfl
  have hInt7 : (0 : Int) * 646164594050000000000 ≤ (1997760753100257678329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1997760753100257678329 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G033082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G033082E2AtanPositive.lo = N3.frac (2264255669245721565915179876471940110558455013373589723619262083011282052331849073116696635334966287241053675560769829851437583158104406619353171859039117390502375703328681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_126b62ae526734d5
  have hBridge10 : q11EdgeS001G033082E2AtanPositive.hi = N3.frac (2264255669247358770749339145165380656104627195907995729137414257466163332372199068239883375287615156779720905417779191195804284749841565282881520417326802752074461697919063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8bab6fb6ef0ebfd1
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1383154871735 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2264255669245721565915179876471940110558455013373589723619262083011282052331849073116696635334966287241053675560769829851437583158104406619353171859039117390502375703328681 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1242332903101098730707212918518705013006777372146415338338181956362059662393246047546239175880884666448163432525216334134293940122375949175117522522256551962030907857043456 rfl
  have hInt13 : (2264255669245721565915179876471940110558455013373589723619262083011282052331849073116696635334966287241053675560769829851437583158104406619353171859039117390502375703328681 : Int) * 1099511627776 < ((1383154871735 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 557592389045894806093862885846519642896526350558783067939587326790898673288499134640246435799051280315284940113039810868271871902885373213642041995119448037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS001G033082E2AtanPositive.lo) = N3.frac (1383154871735) 1099511627776 := root129_rdn_cert (1383154871735 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1383154871737 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2264255669247358770749339145165380656104627195907995729137414257466163332372199068239883375287615156779720905417779191195804284749841565282881520417326802752074461697919063 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1242533363163298843468708081502723741478817901974752582620854359204823425360214951115525273627216793353825674901763944114701641778349833630353705202331942237953751030693887 rfl
  have hInt17 : (2264255669247358770749339145165380656104627195907995729137414257466163332372199068239883375287615156779720905417779191195804284749841565282881520417326802752074461697919063 : Int) * 1099511627776 ≤ (1383154871737 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 557391928983694693332367722862500914424485820730445823656914923948134910321530231070960338052719153409622697736492200887864170246911488758405859315044057762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS001G033082E2AtanPositive.hi) = N3.frac (1383154871737) 1099511627776 := root129_rup_cert (1383154871737 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G033082E2AtanValue.lo = N3.frac (1383154871735) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G033082E2AtanValue.hi = N3.frac (1383154871737) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1383154871735 : Int) * 1099511627776 = (1383154871735 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G033082E2AtanPositive.lo) = q11EdgeS001G033082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1383154871737 : Int) * 1099511627776 = (1383154871737 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G033082E2AtanPositive.hi) = q11EdgeS001G033082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G033082E2 : EV := ⟨⟨((-641092767947 : Rat) / 1099511627776), ((-320546383903 : Rat) / 549755813888)⟩, ⟨((-1915001049327 : Rat) / 2199023255552), ((-1915001048627 : Rat) / 2199023255552)⟩, ⟨((1383154871735 : Rat) / 1099511627776), ((1383154871737 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G033082E2AtU_exact : edge q11EdgeS001G033082E2U q11EdgeS001G033082Y = q11EdgeS001G033082E2 := by
  refine q11Edge082_exact q11EdgeS001G033082E2U q11EdgeS001G033082Y q11EdgeS001G033082E2LogArgument q11EdgeS001G033082E2AtanArgument q11EdgeS001G033082E2LogValue q11EdgeS001G033082E2AtanValue q11EdgeS001G033082E2
    q11EdgeS001G033082E2LogArgument_exact q11EdgeS001G033082E2AtanArgument_exact q11EdgeS001G033082E2LogValue_exact q11EdgeS001G033082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082E2U = N3.frac (1997760753100257678329) (5015923749837104605000) := rfl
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
  have hInt18 : (0 : Int) * 5015923749837104605000 ≤ (1997760753100257678329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1997760753100257678329 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G033082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003184749967420921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003184749967420920 rfl
  have hInt22 : (0 : Int) * 1003184749967420921 ≤ (129232918810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129232918810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G033082E2LogValue.lo = N3.frac (-1915001049327) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G033082E2LogValue.hi = N3.frac (-1915001048627) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1915001049327 : Int) * (2199023255552 : Int) = (-1915001049327 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082E2LogValue.lo) = N3.frac (-1915001049327) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1915001048627 : Int) * (2199023255552 : Int) = (-1915001048627 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082E2LogValue.hi) = N3.frac (-1915001048627) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G033082E2AtanValue.lo = N3.frac (1383154871735) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G033082E2AtanValue.hi = N3.frac (1383154871737) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1915001049327 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4114024304879 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4114024304879) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11030132973967385398172671016960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1997760753100257678329 : Int) * (-4114024304879 : Int) * (11030132973967385398172671016960000 : Int) = (-8218836293587835139283246607267191 : Int) * 5015923749837104605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G033082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082E2LogValue.lo) - (1 : Rat))) = N3.frac (-8218836293587835139283246607267191) (11030132973967385398172671016960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003184749967420921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8617291385912019842322399232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (129232918810000000 : Int) * (1383154871735 : Int) * (8617291385912019842322399232 : Int) = (1396477665942072022151171875 : Int) * 1003184749967420921 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G033082Y * q11EdgeS001G033082E2AtanValue.lo) = N3.frac (1396477665942072022151171875) (8617291385912019842322399232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11030132973967385398172671016960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8617291385912019842322399232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11030132973967385398172671016960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-8218836293587835139283246607267191 : Int) * 8617291385912019842322399232 + (1396477665942072022151171875 : Int) * 11030132973967385398172671016960000) * (11030132973967385398172671016960000 : Int) = (-6431344881181982950929746607267191 : Int) * 11030132973967385398172671016960000 * 8617291385912019842322399232 := rfl
  have hBridge57 : ((q11EdgeS001G033082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082E2AtanValue.lo)) = N3.frac (-6431344881181982950929746607267191) (11030132973967385398172671016960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1915001048627 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4114024304179 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4114024304179) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11030132973967385398172671016960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1997760753100257678329 : Int) * (-4114024304179 : Int) * (11030132973967385398172671016960000 : Int) = (-8218836292189402612113066232436891 : Int) * 5015923749837104605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G033082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082E2LogValue.hi) - (1 : Rat))) = N3.frac (-8218836292189402612113066232436891) (11030132973967385398172671016960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003184749967420921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8617291385912019842322399232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (129232918810000000 : Int) * (1383154871737 : Int) * (8617291385912019842322399232 : Int) = (1396477665944091286507578125 : Int) * 1003184749967420921 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G033082Y * q11EdgeS001G033082E2AtanValue.hi) = N3.frac (1396477665944091286507578125) (8617291385912019842322399232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11030132973967385398172671016960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8617291385912019842322399232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11030132973967385398172671016960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-8218836292189402612113066232436891 : Int) * 8617291385912019842322399232 + (1396477665944091286507578125 : Int) * 11030132973967385398172671016960000) * (11030132973967385398172671016960000 : Int) = (-6431344879780965765383366232436891 : Int) * 11030132973967385398172671016960000 * 8617291385912019842322399232 := rfl
  have hBridge77 : ((q11EdgeS001G033082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082E2AtanValue.hi)) = N3.frac (-6431344879780965765383366232436891) (11030132973967385398172671016960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11030132973967385398172671016960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-641092767947 : Int) * 11030132973967385398172671016960000 ≤ (-6431344881181982950929746607267191 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6978613756782753337547214012022784 rfl
  have hInt80 : (-6431344881181982950929746607267191 : Int) * 1099511627776 < ((-641092767947 : Int)+1) * 11030132973967385398172671016960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4051519217184632060625457004937215 rfl
  have hBridge81 : (rdn ((q11EdgeS001G033082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082E2AtanValue.lo))) = N3.frac (-641092767947) 1099511627776 := root129_rdn_cert (-641092767947 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11030132973967385398172671016960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-641092767806 : Int)-1) * 11030132973967385398172671016960000 < (-6431344879780965765383366232436891 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3194683623599703467897444404035583 rfl
  have hInt84 : (-6431344879780965765383366232436891 : Int) * 1099511627776 ≤ (-641092767806 : Int) * 11030132973967385398172671016960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7835449350367681930275226612924416 rfl
  have hBridge85 : (rup ((q11EdgeS001G033082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082E2AtanValue.hi))) = N3.frac (-641092767806) 1099511627776 := root129_rup_cert (-641092767806 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G033082E2.g.lo = N3.frac (-641092767947) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-641092767947 : Int) * 1099511627776 = (-641092767947 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G033082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082E2AtanValue.lo))) = q11EdgeS001G033082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G033082E2.g.hi = N3.frac (-320546383903) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-641092767806 : Int) * 549755813888 = (-320546383903 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G033082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082E2AtanValue.hi))) = q11EdgeS001G033082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G033082E2.l.lo = N3.frac (-1915001049327) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1915001049327 : Int) * 2199023255552 = (-1915001049327 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082E2LogValue.lo) = q11EdgeS001G033082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G033082E2.l.hi = N3.frac (-1915001048627) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1915001048627 : Int) * 2199023255552 = (-1915001048627 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082E2LogValue.hi) = q11EdgeS001G033082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G033082E2.a.lo = N3.frac (1383154871735) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1383154871735 : Int) * 1099511627776 = (1383154871735 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G033082E2AtanValue.lo = q11EdgeS001G033082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G033082E2.a.hi = N3.frac (1383154871737) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1383154871737 : Int) * 1099511627776 = (1383154871737 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G033082E2AtanValue.hi = q11EdgeS001G033082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G033082E2_exact : edge (q11EdgeS001G033082X - 2) q11EdgeS001G033082Y = q11EdgeS001G033082E2 := by
  rw [q11EdgeS001G033082E2U_exact]
  exact q11EdgeS001G033082E2AtU_exact

end Li2Lean.P0.Q11Data
end
