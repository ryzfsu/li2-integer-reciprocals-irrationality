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
def q11EdgeS001G033082E0U : Rat := ((12029608252774466888329 : Rat) / 5015923749837104605000)
def q11EdgeS001G033082E0LogArgument : Rat := ((145129003397823363341488900742934003756412241 : Rat) / 25159491064179920738934272409712206025000000)
def q11EdgeS001G033082E0AtanArgument : Rat := ((12029608252774466888329 : Rat) / 646164594050000000000)
theorem q11EdgeS001G033082E0U_exact : q11EdgeS001G033082X = q11EdgeS001G033082E0U := by
  have hBridge1 : q11EdgeS001G033082X = N3.frac (12029608252774466888329) (5015923749837104605000) := rfl
  have hBridge2 : q11EdgeS001G033082E0U = N3.frac (12029608252774466888329) (5015923749837104605000) := rfl
  have hInt3 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12029608252774466888329 : Int) * 5015923749837104605000 = (12029608252774466888329 : Int) * 5015923749837104605000 := rfl
  have hBridge6 : q11EdgeS001G033082X = q11EdgeS001G033082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS001G033082E0LogArgument_exact : q11EdgeS001G033082E0U ^ 2 + q11EdgeS001G033082Y ^ 2 = q11EdgeS001G033082E0LogArgument := by
  have hBridge1 : q11EdgeS001G033082E0U = N3.frac (12029608252774466888329) (5015923749837104605000) := rfl
  have hInt2 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12029608252774466888329 : Int) * (12029608252774466888329 : Int) * (25159491064179920738934272409712206025000000 : Int) = (144711474715219562046086400742934003756412241 : Int) * 5015923749837104605000 * 5015923749837104605000 := rfl
  have hBridge6 : (q11EdgeS001G033082E0U * q11EdgeS001G033082E0U) = N3.frac (144711474715219562046086400742934003756412241) (25159491064179920738934272409712206025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082E0U ^ 2) = (q11EdgeS001G033082E0U * q11EdgeS001G033082E0U) := pow_two q11EdgeS001G033082E0U
  have hBridge8 : (q11EdgeS001G033082E0U ^ 2) = N3.frac (144711474715219562046086400742934003756412241) (25159491064179920738934272409712206025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((144711474715219562046086400742934003756412241 : Int) * 1006379642567196829557370896388488241 + (16701147304152051816100000000000000 : Int) * 25159491064179920738934272409712206025000000) * (25159491064179920738934272409712206025000000 : Int) = (145129003397823363341488900742934003756412241 : Int) * 25159491064179920738934272409712206025000000 * 1006379642567196829557370896388488241 := rfl
  have hBridge21 : ((q11EdgeS001G033082E0U ^ 2) + (q11EdgeS001G033082Y ^ 2)) = N3.frac (145129003397823363341488900742934003756412241) (25159491064179920738934272409712206025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G033082E0LogArgument = N3.frac (145129003397823363341488900742934003756412241) (25159491064179920738934272409712206025000000) := rfl
  have hInt23 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (145129003397823363341488900742934003756412241 : Int) * 25159491064179920738934272409712206025000000 = (145129003397823363341488900742934003756412241 : Int) * 25159491064179920738934272409712206025000000 := rfl
  have hBridge26 : ((q11EdgeS001G033082E0U ^ 2) + (q11EdgeS001G033082Y ^ 2)) = q11EdgeS001G033082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G033082E0AtanArgument_exact : q11EdgeS001G033082E0U / q11EdgeS001G033082Y = q11EdgeS001G033082E0AtanArgument := by
  have hBridge1 : q11EdgeS001G033082E0U = N3.frac (12029608252774466888329) (5015923749837104605000) := rfl
  have hBridge2 : q11EdgeS001G033082Y = N3.frac (129232918810000000) (1003184749967420921) := rfl
  have hInt3 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003184749967420921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (129232918810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12029608252774466888329 : Int) * 1003184749967420921 * (646164594050000000000 : Int) = (12029608252774466888329 : Int) * 5015923749837104605000 * (129232918810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G033082E0U / q11EdgeS001G033082Y) = N3.frac (12029608252774466888329) (646164594050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G033082E0AtanArgument = N3.frac (12029608252774466888329) (646164594050000000000) := rfl
  have hInt10 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12029608252774466888329 : Int) * 646164594050000000000 = (12029608252774466888329 : Int) * 646164594050000000000 := rfl
  have hBridge13 : (q11EdgeS001G033082E0U / q11EdgeS001G033082Y) = q11EdgeS001G033082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G033082E0LogK : Int := 3
def q11EdgeS001G033082E0LogDown : Rat := ((49549835623 : Rat) / 68719476736)
def q11EdgeS001G033082E0LogUp : Rat := ((792797369969 : Rat) / 1099511627776)
def q11EdgeS001G033082E0LogY : Rat := ((-19169641113 : Rat) / 118269312359)
theorem q11EdgeS001G033082E0LogK_exact : logRed q11EdgeS001G033082E0LogArgument = q11EdgeS001G033082E0LogK := by
  have hBridge1 : q11EdgeS001G033082E0LogArgument = N3.frac (145129003397823363341488900742934003756412241) (25159491064179920738934272409712206025000000) := rfl
  have hInt2 : (25159491064179920738934272409712206025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (7039826441204907717725549877058819771341361 : Int) * 145129003397823363341488900742934003756412241 + (-40608253676494461102454117860118262821886458 : Int) * 25159491064179920738934272409712206025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G033082E0LogArgument.num = (145129003397823363341488900742934003756412241 : Int) ∧ q11EdgeS001G033082E0LogArgument.den = (25159491064179920738934272409712206025000000 : Nat) := N3.canonical hInt2 (7039826441204907717725549877058819771341361) (-40608253676494461102454117860118262821886458) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 145129003397823363341488900742934003756412241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (145129003397823363341488900742934003756412241 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 145129003397823363341488900742934003756412241 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (145129003397823363341488900742934003756412241 : Int) * 1 * (100637964256719682955737089638848824100000000 : Int) = (145129003397823363341488900742934003756412241 : Int) * 25159491064179920738934272409712206025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G033082E0LogArgument / pow2z (2 : Int)) = N3.frac (145129003397823363341488900742934003756412241) (100637964256719682955737089638848824100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (100637964256719682955737089638848824100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100637964256719682955737089638848824099999999 rfl
  have hInt41 : (4 : Int) * 100637964256719682955737089638848824100000000 < (145129003397823363341488900742934003756412241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32835153166591358201518343673406714869236722 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G033082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G033082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G033082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 145129003397823363341488900742934003756412241 : Int) - (Nat.log2 25159491064179920738934272409712206025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G033082E0LogArgument (2) he hBridge42
theorem q11EdgeS001G033082E0LogDown_exact : rdn (q11EdgeS001G033082E0LogArgument / pow2z q11EdgeS001G033082E0LogK) = q11EdgeS001G033082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G033082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G033082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G033082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082E0LogArgument = N3.frac (145129003397823363341488900742934003756412241) (25159491064179920738934272409712206025000000) := rfl
  have hInt10 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (201275928513439365911474179277697648200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145129003397823363341488900742934003756412241 : Int) * 1 * (201275928513439365911474179277697648200000000 : Int) = (145129003397823363341488900742934003756412241 : Int) * 25159491064179920738934272409712206025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082E0LogArgument / pow2z q11EdgeS001G033082E0LogK) = N3.frac (145129003397823363341488900742934003756412241) (201275928513439365911474179277697648200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (201275928513439365911474179277697648200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (792797369968 : Int) * 201275928513439365911474179277697648200000000 ≤ (145129003397823363341488900742934003756412241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127491886269225366200240789094812442002006016 rfl
  have hInt18 : (145129003397823363341488900742934003756412241 : Int) * 1099511627776 < ((792797369968 : Int)+1) * 201275928513439365911474179277697648200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73784042244213999711233390182885206197993983 rfl
  have hBridge19 : (rdn (q11EdgeS001G033082E0LogArgument / pow2z q11EdgeS001G033082E0LogK)) = N3.frac (792797369968) 1099511627776 := root129_rdn_cert (792797369968 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G033082E0LogDown = N3.frac (49549835623) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (792797369968 : Int) * 68719476736 = (49549835623 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G033082E0LogArgument / pow2z q11EdgeS001G033082E0LogK)) = q11EdgeS001G033082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G033082E0LogUp_exact : rup (q11EdgeS001G033082E0LogArgument / pow2z q11EdgeS001G033082E0LogK) = q11EdgeS001G033082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G033082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G033082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G033082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082E0LogArgument = N3.frac (145129003397823363341488900742934003756412241) (25159491064179920738934272409712206025000000) := rfl
  have hInt10 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (201275928513439365911474179277697648200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145129003397823363341488900742934003756412241 : Int) * 1 * (201275928513439365911474179277697648200000000 : Int) = (145129003397823363341488900742934003756412241 : Int) * 25159491064179920738934272409712206025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082E0LogArgument / pow2z q11EdgeS001G033082E0LogK) = N3.frac (145129003397823363341488900742934003756412241) (201275928513439365911474179277697648200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (201275928513439365911474179277697648200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((792797369969 : Int)-1) * 201275928513439365911474179277697648200000000 < (145129003397823363341488900742934003756412241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127491886269225366200240789094812442002006015 rfl
  have hInt18 : (145129003397823363341488900742934003756412241 : Int) * 1099511627776 ≤ (792797369969 : Int) * 201275928513439365911474179277697648200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73784042244213999711233390182885206197993984 rfl
  have hBridge19 : (rup (q11EdgeS001G033082E0LogArgument / pow2z q11EdgeS001G033082E0LogK)) = N3.frac (792797369969) 1099511627776 := root129_rup_cert (792797369969 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G033082E0LogUp = N3.frac (792797369969) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (792797369969 : Int) * 1099511627776 = (792797369969 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G033082E0LogArgument / pow2z q11EdgeS001G033082E0LogK)) = q11EdgeS001G033082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G033082E0LogY_exact : logCoordinate q11EdgeS001G033082E0LogDown = q11EdgeS001G033082E0LogY := by
  have hBridge1 : q11EdgeS001G033082E0LogDown = N3.frac (49549835623) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((49549835623 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-19169641113 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS001G033082E0LogDown - (1 : Rat)) = N3.frac (-19169641113) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((49549835623 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (118269312359 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS001G033082E0LogDown + (1 : Rat)) = N3.frac (118269312359) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (118269312359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (118269312359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-19169641113 : Int) * 68719476736 * (118269312359 : Int) = (-19169641113 : Int) * 68719476736 * (118269312359 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G033082E0LogDown - (1 : Rat)) / (q11EdgeS001G033082E0LogDown + (1 : Rat))) = N3.frac (-19169641113) (118269312359) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G033082E0LogDown = ((q11EdgeS001G033082E0LogDown - (1 : Rat)) / (q11EdgeS001G033082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G033082E0LogDown = N3.frac (-19169641113) (118269312359) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G033082E0LogY = N3.frac (-19169641113) (118269312359) := rfl
  have hInt23 : (118269312359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (118269312359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-19169641113 : Int) * 118269312359 = (-19169641113 : Int) * 118269312359 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G033082E0LogDown = q11EdgeS001G033082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G033082E0LogH0 : Rat := ((29711911569909755841111680846114101332924931530777015791866909387540874051399052510116385882899131323580779004756 : Rat) / 29449871689458271681721542437250397694895460162816740056846144340479400244871557455963040799864410123666605362055)
def q11EdgeS001G033082E0LogH1 : Rat := ((2139245774547210317001275235480455098242955923208411988480106734962878770010125116603340887 : Rat) / 6316267553215921944667964200810439903786533140675460012427873216190796240623851630721796965)
def q11EdgeS001G033082E0LogH2 : Rat := ((30680766388387949786166425960439728995721647647125816672662295343776 : Rat) / 150520315502347701821458302056717014837729580544583232060898984241255)
def q11EdgeS001G033082E0LogH3 : Rat := ((2197113530466979524897876508864586620618313815 : Rat) / 15065342591930176941786910843022829284808820397)
def q11EdgeS001G033082E0LogH4 : Rat := ((157171208968188790502612 : Rat) / 1384775394341200304343219)
def q11EdgeS001G033082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G033082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G033082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G033082E0LogP1 : Rat := ((367475140401219878769 : Rat) / 13987630245870710144881)
def q11EdgeS001G033082E0LogP2 : Rat := ((135037978812896262403819996439411056955361 : Rat) / 195653799895197103140089751208088692010504161)
def q11EdgeS001G033082E0LogP3 : Rat := ((49623100223766009320841518661805951166137773150928094664630609 : Rat) / 2736733009133594578571969128303945724322356009901513310198163349841)
def q11EdgeS001G033082E0LogP4 : Rat := ((18235255721872219858338877020390712700161276285406074238385379371739508655146640321 : Rat) / 38280409413429829967684631520063272144160806913184606135926504340550280246205161398313921)
def q11EdgeS001G033082E0LogP5 : Rat := ((6701003156647142144605144633782498596032304716130493005580000408444283904412622419754681197509267244849 : Rat) / 535452212535604939667664407950007230816281093869395273760838988008716368088573771926600741815716547703029188401)
def q11EdgeS001G033082E0LogP6 : Rat := ((2462452075817926164329328456788259198466699608696707178108074793776130614380761113485940590117430252883212502592338419710881 : Rat) / 7489707563281419467020551502540550930371547351178279130253808644954070166895470181663490650255820181402080984048964480640206554725281)
theorem q11EdgeS001G033082E0LogH6_exact : hsum (q11EdgeS001G033082E0LogY ^ 2) 6 0 = q11EdgeS001G033082E0LogH6 := by
  have hBridge1 : q11EdgeS001G033082E0LogY = N3.frac (-19169641113) (118269312359) := rfl
  have hInt2 : (118269312359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (118269312359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13987630245870710144881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19169641113 : Int) * (-19169641113 : Int) * (13987630245870710144881 : Int) = (367475140401219878769 : Int) * 118269312359 * 118269312359 := rfl
  have hBridge6 : (q11EdgeS001G033082E0LogY * q11EdgeS001G033082E0LogY) = N3.frac (367475140401219878769) (13987630245870710144881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082E0LogY ^ 2) = (q11EdgeS001G033082E0LogY * q11EdgeS001G033082E0LogY) := pow_two q11EdgeS001G033082E0LogY
  have hBridge8 : (q11EdgeS001G033082E0LogY ^ 2) = N3.frac (367475140401219878769) (13987630245870710144881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G033082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G033082E0LogH5_exact : hsum (q11EdgeS001G033082E0LogY ^ 2) 5 1 = q11EdgeS001G033082E0LogH5 := by
  have hBridge1 : q11EdgeS001G033082E0LogY = N3.frac (-19169641113) (118269312359) := rfl
  have hInt2 : (118269312359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (118269312359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13987630245870710144881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19169641113 : Int) * (-19169641113 : Int) * (13987630245870710144881 : Int) = (367475140401219878769 : Int) * 118269312359 * 118269312359 := rfl
  have hBridge6 : (q11EdgeS001G033082E0LogY * q11EdgeS001G033082E0LogY) = N3.frac (367475140401219878769) (13987630245870710144881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082E0LogY ^ 2) = (q11EdgeS001G033082E0LogY * q11EdgeS001G033082E0LogY) := pow_two q11EdgeS001G033082E0LogY
  have hBridge8 : (q11EdgeS001G033082E0LogY ^ 2) = N3.frac (367475140401219878769) (13987630245870710144881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (13987630245870710144881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (367475140401219878769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 13987630245870710144881 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G033082E0LogY ^ 2) * q11EdgeS001G033082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G033082E0LogY ^ 2) * q11EdgeS001G033082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G033082E0LogY ^ 2) * q11EdgeS001G033082E0LogH6)) = q11EdgeS001G033082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082E0LogY ^ 2) 5 0 q11EdgeS001G033082E0LogH6 q11EdgeS001G033082E0LogH5 q11EdgeS001G033082E0LogH6_exact hBridge32
theorem q11EdgeS001G033082E0LogH4_exact : hsum (q11EdgeS001G033082E0LogY ^ 2) 4 2 = q11EdgeS001G033082E0LogH4 := by
  have hBridge1 : q11EdgeS001G033082E0LogY = N3.frac (-19169641113) (118269312359) := rfl
  have hInt2 : (118269312359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (118269312359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13987630245870710144881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19169641113 : Int) * (-19169641113 : Int) * (13987630245870710144881 : Int) = (367475140401219878769 : Int) * 118269312359 * 118269312359 := rfl
  have hBridge6 : (q11EdgeS001G033082E0LogY * q11EdgeS001G033082E0LogY) = N3.frac (367475140401219878769) (13987630245870710144881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082E0LogY ^ 2) = (q11EdgeS001G033082E0LogY * q11EdgeS001G033082E0LogY) := pow_two q11EdgeS001G033082E0LogY
  have hBridge8 : (q11EdgeS001G033082E0LogY ^ 2) = N3.frac (367475140401219878769) (13987630245870710144881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082E0LogH4 = N3.frac (157171208968188790502612) (1384775394341200304343219) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (13987630245870710144881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (153863932704577811593691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (367475140401219878769 : Int) * (1 : Int) * (153863932704577811593691 : Int) = (367475140401219878769 : Int) * 13987630245870710144881 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G033082E0LogY ^ 2) * q11EdgeS001G033082E0LogH5) = N3.frac (367475140401219878769) (153863932704577811593691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (153863932704577811593691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1384775394341200304343219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 153863932704577811593691 + (367475140401219878769 : Int) * 9) * (1384775394341200304343219 : Int) = (157171208968188790502612 : Int) * 9 * 153863932704577811593691 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G033082E0LogY ^ 2) * q11EdgeS001G033082E0LogH5)) = N3.frac (157171208968188790502612) (1384775394341200304343219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1384775394341200304343219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1384775394341200304343219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (157171208968188790502612 : Int) * 1384775394341200304343219 = (157171208968188790502612 : Int) * 1384775394341200304343219 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G033082E0LogY ^ 2) * q11EdgeS001G033082E0LogH5)) = q11EdgeS001G033082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082E0LogY ^ 2) 4 1 q11EdgeS001G033082E0LogH5 q11EdgeS001G033082E0LogH4 q11EdgeS001G033082E0LogH5_exact hBridge32
theorem q11EdgeS001G033082E0LogH3_exact : hsum (q11EdgeS001G033082E0LogY ^ 2) 3 3 = q11EdgeS001G033082E0LogH3 := by
  have hBridge1 : q11EdgeS001G033082E0LogY = N3.frac (-19169641113) (118269312359) := rfl
  have hInt2 : (118269312359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (118269312359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13987630245870710144881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19169641113 : Int) * (-19169641113 : Int) * (13987630245870710144881 : Int) = (367475140401219878769 : Int) * 118269312359 * 118269312359 := rfl
  have hBridge6 : (q11EdgeS001G033082E0LogY * q11EdgeS001G033082E0LogY) = N3.frac (367475140401219878769) (13987630245870710144881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082E0LogY ^ 2) = (q11EdgeS001G033082E0LogY * q11EdgeS001G033082E0LogY) := pow_two q11EdgeS001G033082E0LogY
  have hBridge8 : (q11EdgeS001G033082E0LogY ^ 2) = N3.frac (367475140401219878769) (13987630245870710144881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082E0LogH3 = N3.frac (2197113530466979524897876508864586620618313815) (15065342591930176941786910843022829284808820397) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082E0LogH4 = N3.frac (157171208968188790502612) (1384775394341200304343219) := rfl
  have hInt19 : (13987630245870710144881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1384775394341200304343219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2152191798847168134540987263288975612115545771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (367475140401219878769 : Int) * (157171208968188790502612 : Int) * (2152191798847168134540987263288975612115545771 : Int) = (6417390231401627193841320796515858357538292 : Int) * 13987630245870710144881 * 1384775394341200304343219 := rfl
  have hBridge23 : ((q11EdgeS001G033082E0LogY ^ 2) * q11EdgeS001G033082E0LogH4) = N3.frac (6417390231401627193841320796515858357538292) (2152191798847168134540987263288975612115545771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2152191798847168134540987263288975612115545771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15065342591930176941786910843022829284808820397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2152191798847168134540987263288975612115545771 + (6417390231401627193841320796515858357538292 : Int) * 7) * (15065342591930176941786910843022829284808820397 : Int) = (2197113530466979524897876508864586620618313815 : Int) * 7 * 2152191798847168134540987263288975612115545771 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G033082E0LogY ^ 2) * q11EdgeS001G033082E0LogH4)) = N3.frac (2197113530466979524897876508864586620618313815) (15065342591930176941786910843022829284808820397) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15065342591930176941786910843022829284808820397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15065342591930176941786910843022829284808820397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2197113530466979524897876508864586620618313815 : Int) * 15065342591930176941786910843022829284808820397 = (2197113530466979524897876508864586620618313815 : Int) * 15065342591930176941786910843022829284808820397 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G033082E0LogY ^ 2) * q11EdgeS001G033082E0LogH4)) = q11EdgeS001G033082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082E0LogY ^ 2) 3 2 q11EdgeS001G033082E0LogH4 q11EdgeS001G033082E0LogH3 q11EdgeS001G033082E0LogH4_exact hBridge32
theorem q11EdgeS001G033082E0LogH2_exact : hsum (q11EdgeS001G033082E0LogY ^ 2) 2 4 = q11EdgeS001G033082E0LogH2 := by
  have hBridge1 : q11EdgeS001G033082E0LogY = N3.frac (-19169641113) (118269312359) := rfl
  have hInt2 : (118269312359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (118269312359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13987630245870710144881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19169641113 : Int) * (-19169641113 : Int) * (13987630245870710144881 : Int) = (367475140401219878769 : Int) * 118269312359 * 118269312359 := rfl
  have hBridge6 : (q11EdgeS001G033082E0LogY * q11EdgeS001G033082E0LogY) = N3.frac (367475140401219878769) (13987630245870710144881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082E0LogY ^ 2) = (q11EdgeS001G033082E0LogY * q11EdgeS001G033082E0LogY) := pow_two q11EdgeS001G033082E0LogY
  have hBridge8 : (q11EdgeS001G033082E0LogY ^ 2) = N3.frac (367475140401219878769) (13987630245870710144881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082E0LogH2 = N3.frac (30680766388387949786166425960439728995721647647125816672662295343776) (150520315502347701821458302056717014837729580544583232060898984241255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082E0LogH3 = N3.frac (2197113530466979524897876508864586620618313815) (15065342591930176941786910843022829284808820397) := rfl
  have hInt19 : (13987630245870710144881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15065342591930176941786910843022829284808820397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (30104063100469540364291660411343402967545916108916646412179796848251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (367475140401219878769 : Int) * (2197113530466979524897876508864586620618313815 : Int) * (30104063100469540364291660411343402967545916108916646412179796848251 : Int) = (115340657583681884374953109819265205635146307641834052096499699105 : Int) * 13987630245870710144881 * 15065342591930176941786910843022829284808820397 := rfl
  have hBridge23 : ((q11EdgeS001G033082E0LogY ^ 2) * q11EdgeS001G033082E0LogH3) = N3.frac (115340657583681884374953109819265205635146307641834052096499699105) (30104063100469540364291660411343402967545916108916646412179796848251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30104063100469540364291660411343402967545916108916646412179796848251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (150520315502347701821458302056717014837729580544583232060898984241255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 30104063100469540364291660411343402967545916108916646412179796848251 + (115340657583681884374953109819265205635146307641834052096499699105 : Int) * 5) * (150520315502347701821458302056717014837729580544583232060898984241255 : Int) = (30680766388387949786166425960439728995721647647125816672662295343776 : Int) * 5 * 30104063100469540364291660411343402967545916108916646412179796848251 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G033082E0LogY ^ 2) * q11EdgeS001G033082E0LogH3)) = N3.frac (30680766388387949786166425960439728995721647647125816672662295343776) (150520315502347701821458302056717014837729580544583232060898984241255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (150520315502347701821458302056717014837729580544583232060898984241255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (150520315502347701821458302056717014837729580544583232060898984241255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30680766388387949786166425960439728995721647647125816672662295343776 : Int) * 150520315502347701821458302056717014837729580544583232060898984241255 = (30680766388387949786166425960439728995721647647125816672662295343776 : Int) * 150520315502347701821458302056717014837729580544583232060898984241255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G033082E0LogY ^ 2) * q11EdgeS001G033082E0LogH3)) = q11EdgeS001G033082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082E0LogY ^ 2) 2 3 q11EdgeS001G033082E0LogH3 q11EdgeS001G033082E0LogH2 q11EdgeS001G033082E0LogH3_exact hBridge32
theorem q11EdgeS001G033082E0LogH1_exact : hsum (q11EdgeS001G033082E0LogY ^ 2) 1 5 = q11EdgeS001G033082E0LogH1 := by
  have hBridge1 : q11EdgeS001G033082E0LogY = N3.frac (-19169641113) (118269312359) := rfl
  have hInt2 : (118269312359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (118269312359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13987630245870710144881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19169641113 : Int) * (-19169641113 : Int) * (13987630245870710144881 : Int) = (367475140401219878769 : Int) * 118269312359 * 118269312359 := rfl
  have hBridge6 : (q11EdgeS001G033082E0LogY * q11EdgeS001G033082E0LogY) = N3.frac (367475140401219878769) (13987630245870710144881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082E0LogY ^ 2) = (q11EdgeS001G033082E0LogY * q11EdgeS001G033082E0LogY) := pow_two q11EdgeS001G033082E0LogY
  have hBridge8 : (q11EdgeS001G033082E0LogY ^ 2) = N3.frac (367475140401219878769) (13987630245870710144881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082E0LogH1 = N3.frac (2139245774547210317001275235480455098242955923208411988480106734962878770010125116603340887) (6316267553215921944667964200810439903786533140675460012427873216190796240623851630721796965) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082E0LogH2 = N3.frac (30680766388387949786166425960439728995721647647125816672662295343776) (150520315502347701821458302056717014837729580544583232060898984241255) := rfl
  have hInt19 : (13987630245870710144881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (150520315502347701821458302056717014837729580544583232060898984241255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2105422517738640648222654733603479967928844380225153337475957738730265413541283876907265655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (367475140401219878769 : Int) * (30680766388387949786166425960439728995721647647125816672662295343776 : Int) * (2105422517738640648222654733603479967928844380225153337475957738730265413541283876907265655 : Int) = (11274418936189889592873500625658376771370514327752883668049665410871118822947079898691744 : Int) * 13987630245870710144881 * 150520315502347701821458302056717014837729580544583232060898984241255 := rfl
  have hBridge23 : ((q11EdgeS001G033082E0LogY ^ 2) * q11EdgeS001G033082E0LogH2) = N3.frac (11274418936189889592873500625658376771370514327752883668049665410871118822947079898691744) (2105422517738640648222654733603479967928844380225153337475957738730265413541283876907265655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2105422517738640648222654733603479967928844380225153337475957738730265413541283876907265655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6316267553215921944667964200810439903786533140675460012427873216190796240623851630721796965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2105422517738640648222654733603479967928844380225153337475957738730265413541283876907265655 + (11274418936189889592873500625658376771370514327752883668049665410871118822947079898691744 : Int) * 3) * (6316267553215921944667964200810439903786533140675460012427873216190796240623851630721796965 : Int) = (2139245774547210317001275235480455098242955923208411988480106734962878770010125116603340887 : Int) * 3 * 2105422517738640648222654733603479967928844380225153337475957738730265413541283876907265655 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G033082E0LogY ^ 2) * q11EdgeS001G033082E0LogH2)) = N3.frac (2139245774547210317001275235480455098242955923208411988480106734962878770010125116603340887) (6316267553215921944667964200810439903786533140675460012427873216190796240623851630721796965) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6316267553215921944667964200810439903786533140675460012427873216190796240623851630721796965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6316267553215921944667964200810439903786533140675460012427873216190796240623851630721796965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2139245774547210317001275235480455098242955923208411988480106734962878770010125116603340887 : Int) * 6316267553215921944667964200810439903786533140675460012427873216190796240623851630721796965 = (2139245774547210317001275235480455098242955923208411988480106734962878770010125116603340887 : Int) * 6316267553215921944667964200810439903786533140675460012427873216190796240623851630721796965 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G033082E0LogY ^ 2) * q11EdgeS001G033082E0LogH2)) = q11EdgeS001G033082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082E0LogY ^ 2) 1 4 q11EdgeS001G033082E0LogH2 q11EdgeS001G033082E0LogH1 q11EdgeS001G033082E0LogH2_exact hBridge32
theorem q11EdgeS001G033082E0LogH0_exact : hsum (q11EdgeS001G033082E0LogY ^ 2) 0 6 = q11EdgeS001G033082E0LogH0 := by
  have hBridge1 : q11EdgeS001G033082E0LogY = N3.frac (-19169641113) (118269312359) := rfl
  have hInt2 : (118269312359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (118269312359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13987630245870710144881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19169641113 : Int) * (-19169641113 : Int) * (13987630245870710144881 : Int) = (367475140401219878769 : Int) * 118269312359 * 118269312359 := rfl
  have hBridge6 : (q11EdgeS001G033082E0LogY * q11EdgeS001G033082E0LogY) = N3.frac (367475140401219878769) (13987630245870710144881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082E0LogY ^ 2) = (q11EdgeS001G033082E0LogY * q11EdgeS001G033082E0LogY) := pow_two q11EdgeS001G033082E0LogY
  have hBridge8 : (q11EdgeS001G033082E0LogY ^ 2) = N3.frac (367475140401219878769) (13987630245870710144881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082E0LogH0 = N3.frac (29711911569909755841111680846114101332924931530777015791866909387540874051399052510116385882899131323580779004756) (29449871689458271681721542437250397694895460162816740056846144340479400244871557455963040799864410123666605362055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082E0LogH1 = N3.frac (2139245774547210317001275235480455098242955923208411988480106734962878770010125116603340887) (6316267553215921944667964200810439903786533140675460012427873216190796240623851630721796965) := rfl
  have hInt19 : (13987630245870710144881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6316267553215921944667964200810439903786533140675460012427873216190796240623851630721796965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29449871689458271681721542437250397694895460162816740056846144340479400244871557455963040799864410123666605362055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (367475140401219878769 : Int) * (2139245774547210317001275235480455098242955923208411988480106734962878770010125116603340887 : Int) * (29449871689458271681721542437250397694895460162816740056846144340479400244871557455963040799864410123666605362055 : Int) = (262039880451484159390138408863703638029471367960275735020765047061473806527495054153345083034721199914173642701 : Int) * 13987630245870710144881 * 6316267553215921944667964200810439903786533140675460012427873216190796240623851630721796965 := rfl
  have hBridge23 : ((q11EdgeS001G033082E0LogY ^ 2) * q11EdgeS001G033082E0LogH1) = N3.frac (262039880451484159390138408863703638029471367960275735020765047061473806527495054153345083034721199914173642701) (29449871689458271681721542437250397694895460162816740056846144340479400244871557455963040799864410123666605362055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29449871689458271681721542437250397694895460162816740056846144340479400244871557455963040799864410123666605362055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29449871689458271681721542437250397694895460162816740056846144340479400244871557455963040799864410123666605362055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 29449871689458271681721542437250397694895460162816740056846144340479400244871557455963040799864410123666605362055 + (262039880451484159390138408863703638029471367960275735020765047061473806527495054153345083034721199914173642701 : Int) * 1) * (29449871689458271681721542437250397694895460162816740056846144340479400244871557455963040799864410123666605362055 : Int) = (29711911569909755841111680846114101332924931530777015791866909387540874051399052510116385882899131323580779004756 : Int) * 1 * 29449871689458271681721542437250397694895460162816740056846144340479400244871557455963040799864410123666605362055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G033082E0LogY ^ 2) * q11EdgeS001G033082E0LogH1)) = N3.frac (29711911569909755841111680846114101332924931530777015791866909387540874051399052510116385882899131323580779004756) (29449871689458271681721542437250397694895460162816740056846144340479400244871557455963040799864410123666605362055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29449871689458271681721542437250397694895460162816740056846144340479400244871557455963040799864410123666605362055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29449871689458271681721542437250397694895460162816740056846144340479400244871557455963040799864410123666605362055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29711911569909755841111680846114101332924931530777015791866909387540874051399052510116385882899131323580779004756 : Int) * 29449871689458271681721542437250397694895460162816740056846144340479400244871557455963040799864410123666605362055 = (29711911569909755841111680846114101332924931530777015791866909387540874051399052510116385882899131323580779004756 : Int) * 29449871689458271681721542437250397694895460162816740056846144340479400244871557455963040799864410123666605362055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G033082E0LogY ^ 2) * q11EdgeS001G033082E0LogH1)) = q11EdgeS001G033082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082E0LogY ^ 2) 0 5 q11EdgeS001G033082E0LogH1 q11EdgeS001G033082E0LogH0 q11EdgeS001G033082E0LogH1_exact hBridge32
theorem q11EdgeS001G033082E0LogP0_exact : (q11EdgeS001G033082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G033082E0LogP0 := by
  have hBridge1 : q11EdgeS001G033082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G033082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G033082E0LogP1_exact : (q11EdgeS001G033082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G033082E0LogP1 := by
  have hBridge1 : q11EdgeS001G033082E0LogP1 = N3.frac (367475140401219878769) (13987630245870710144881) := rfl
  have hBridge2 : q11EdgeS001G033082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G033082E0LogY = N3.frac (-19169641113) (118269312359) := rfl
  have hInt4 : (118269312359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (118269312359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13987630245870710144881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19169641113 : Int) * (-19169641113 : Int) * (13987630245870710144881 : Int) = (367475140401219878769 : Int) * 118269312359 * 118269312359 := rfl
  have hBridge8 : (q11EdgeS001G033082E0LogY * q11EdgeS001G033082E0LogY) = N3.frac (367475140401219878769) (13987630245870710144881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082E0LogY ^ 2) = (q11EdgeS001G033082E0LogY * q11EdgeS001G033082E0LogY) := pow_two q11EdgeS001G033082E0LogY
  have hBridge10 : (q11EdgeS001G033082E0LogY ^ 2) = N3.frac (367475140401219878769) (13987630245870710144881) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13987630245870710144881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13987630245870710144881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (367475140401219878769 : Int) * (13987630245870710144881 : Int) = (367475140401219878769 : Int) * 1 * 13987630245870710144881 := rfl
  have hBridge15 : (q11EdgeS001G033082E0LogP0 * (q11EdgeS001G033082E0LogY ^ 2)) = N3.frac (367475140401219878769) (13987630245870710144881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13987630245870710144881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13987630245870710144881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (367475140401219878769 : Int) * 13987630245870710144881 = (367475140401219878769 : Int) * 13987630245870710144881 := rfl
  have hBridge19 : (q11EdgeS001G033082E0LogP0 * (q11EdgeS001G033082E0LogY ^ 2)) = q11EdgeS001G033082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082E0LogY ^ 2) 0 q11EdgeS001G033082E0LogP0 q11EdgeS001G033082E0LogP1 q11EdgeS001G033082E0LogP0_exact hBridge19
theorem q11EdgeS001G033082E0LogP2_exact : (q11EdgeS001G033082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G033082E0LogP2 := by
  have hBridge1 : q11EdgeS001G033082E0LogP2 = N3.frac (135037978812896262403819996439411056955361) (195653799895197103140089751208088692010504161) := rfl
  have hBridge2 : q11EdgeS001G033082E0LogP1 = N3.frac (367475140401219878769) (13987630245870710144881) := rfl
  have hBridge3 : q11EdgeS001G033082E0LogY = N3.frac (-19169641113) (118269312359) := rfl
  have hInt4 : (118269312359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (118269312359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13987630245870710144881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19169641113 : Int) * (-19169641113 : Int) * (13987630245870710144881 : Int) = (367475140401219878769 : Int) * 118269312359 * 118269312359 := rfl
  have hBridge8 : (q11EdgeS001G033082E0LogY * q11EdgeS001G033082E0LogY) = N3.frac (367475140401219878769) (13987630245870710144881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082E0LogY ^ 2) = (q11EdgeS001G033082E0LogY * q11EdgeS001G033082E0LogY) := pow_two q11EdgeS001G033082E0LogY
  have hBridge10 : (q11EdgeS001G033082E0LogY ^ 2) = N3.frac (367475140401219878769) (13987630245870710144881) := hBridge9.trans hBridge8
  have hInt11 : (13987630245870710144881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13987630245870710144881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (195653799895197103140089751208088692010504161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (367475140401219878769 : Int) * (367475140401219878769 : Int) * (195653799895197103140089751208088692010504161 : Int) = (135037978812896262403819996439411056955361 : Int) * 13987630245870710144881 * 13987630245870710144881 := rfl
  have hBridge15 : (q11EdgeS001G033082E0LogP1 * (q11EdgeS001G033082E0LogY ^ 2)) = N3.frac (135037978812896262403819996439411056955361) (195653799895197103140089751208088692010504161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (195653799895197103140089751208088692010504161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (195653799895197103140089751208088692010504161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (135037978812896262403819996439411056955361 : Int) * 195653799895197103140089751208088692010504161 = (135037978812896262403819996439411056955361 : Int) * 195653799895197103140089751208088692010504161 := rfl
  have hBridge19 : (q11EdgeS001G033082E0LogP1 * (q11EdgeS001G033082E0LogY ^ 2)) = q11EdgeS001G033082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082E0LogY ^ 2) 1 q11EdgeS001G033082E0LogP1 q11EdgeS001G033082E0LogP2 q11EdgeS001G033082E0LogP1_exact hBridge19
theorem q11EdgeS001G033082E0LogP3_exact : (q11EdgeS001G033082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G033082E0LogP3 := by
  have hBridge1 : q11EdgeS001G033082E0LogP3 = N3.frac (49623100223766009320841518661805951166137773150928094664630609) (2736733009133594578571969128303945724322356009901513310198163349841) := rfl
  have hBridge2 : q11EdgeS001G033082E0LogP2 = N3.frac (135037978812896262403819996439411056955361) (195653799895197103140089751208088692010504161) := rfl
  have hBridge3 : q11EdgeS001G033082E0LogY = N3.frac (-19169641113) (118269312359) := rfl
  have hInt4 : (118269312359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (118269312359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13987630245870710144881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19169641113 : Int) * (-19169641113 : Int) * (13987630245870710144881 : Int) = (367475140401219878769 : Int) * 118269312359 * 118269312359 := rfl
  have hBridge8 : (q11EdgeS001G033082E0LogY * q11EdgeS001G033082E0LogY) = N3.frac (367475140401219878769) (13987630245870710144881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082E0LogY ^ 2) = (q11EdgeS001G033082E0LogY * q11EdgeS001G033082E0LogY) := pow_two q11EdgeS001G033082E0LogY
  have hBridge10 : (q11EdgeS001G033082E0LogY ^ 2) = N3.frac (367475140401219878769) (13987630245870710144881) := hBridge9.trans hBridge8
  have hInt11 : (195653799895197103140089751208088692010504161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13987630245870710144881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2736733009133594578571969128303945724322356009901513310198163349841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (135037978812896262403819996439411056955361 : Int) * (367475140401219878769 : Int) * (2736733009133594578571969128303945724322356009901513310198163349841 : Int) = (49623100223766009320841518661805951166137773150928094664630609 : Int) * 195653799895197103140089751208088692010504161 * 13987630245870710144881 := rfl
  have hBridge15 : (q11EdgeS001G033082E0LogP2 * (q11EdgeS001G033082E0LogY ^ 2)) = N3.frac (49623100223766009320841518661805951166137773150928094664630609) (2736733009133594578571969128303945724322356009901513310198163349841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2736733009133594578571969128303945724322356009901513310198163349841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2736733009133594578571969128303945724322356009901513310198163349841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (49623100223766009320841518661805951166137773150928094664630609 : Int) * 2736733009133594578571969128303945724322356009901513310198163349841 = (49623100223766009320841518661805951166137773150928094664630609 : Int) * 2736733009133594578571969128303945724322356009901513310198163349841 := rfl
  have hBridge19 : (q11EdgeS001G033082E0LogP2 * (q11EdgeS001G033082E0LogY ^ 2)) = q11EdgeS001G033082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082E0LogY ^ 2) 2 q11EdgeS001G033082E0LogP2 q11EdgeS001G033082E0LogP3 q11EdgeS001G033082E0LogP2_exact hBridge19
theorem q11EdgeS001G033082E0LogP4_exact : (q11EdgeS001G033082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G033082E0LogP4 := by
  have hBridge1 : q11EdgeS001G033082E0LogP4 = N3.frac (18235255721872219858338877020390712700161276285406074238385379371739508655146640321) (38280409413429829967684631520063272144160806913184606135926504340550280246205161398313921) := rfl
  have hBridge2 : q11EdgeS001G033082E0LogP3 = N3.frac (49623100223766009320841518661805951166137773150928094664630609) (2736733009133594578571969128303945724322356009901513310198163349841) := rfl
  have hBridge3 : q11EdgeS001G033082E0LogY = N3.frac (-19169641113) (118269312359) := rfl
  have hInt4 : (118269312359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (118269312359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13987630245870710144881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19169641113 : Int) * (-19169641113 : Int) * (13987630245870710144881 : Int) = (367475140401219878769 : Int) * 118269312359 * 118269312359 := rfl
  have hBridge8 : (q11EdgeS001G033082E0LogY * q11EdgeS001G033082E0LogY) = N3.frac (367475140401219878769) (13987630245870710144881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082E0LogY ^ 2) = (q11EdgeS001G033082E0LogY * q11EdgeS001G033082E0LogY) := pow_two q11EdgeS001G033082E0LogY
  have hBridge10 : (q11EdgeS001G033082E0LogY ^ 2) = N3.frac (367475140401219878769) (13987630245870710144881) := hBridge9.trans hBridge8
  have hInt11 : (2736733009133594578571969128303945724322356009901513310198163349841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13987630245870710144881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38280409413429829967684631520063272144160806913184606135926504340550280246205161398313921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49623100223766009320841518661805951166137773150928094664630609 : Int) * (367475140401219878769 : Int) * (38280409413429829967684631520063272144160806913184606135926504340550280246205161398313921 : Int) = (18235255721872219858338877020390712700161276285406074238385379371739508655146640321 : Int) * 2736733009133594578571969128303945724322356009901513310198163349841 * 13987630245870710144881 := rfl
  have hBridge15 : (q11EdgeS001G033082E0LogP3 * (q11EdgeS001G033082E0LogY ^ 2)) = N3.frac (18235255721872219858338877020390712700161276285406074238385379371739508655146640321) (38280409413429829967684631520063272144160806913184606135926504340550280246205161398313921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38280409413429829967684631520063272144160806913184606135926504340550280246205161398313921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38280409413429829967684631520063272144160806913184606135926504340550280246205161398313921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18235255721872219858338877020390712700161276285406074238385379371739508655146640321 : Int) * 38280409413429829967684631520063272144160806913184606135926504340550280246205161398313921 = (18235255721872219858338877020390712700161276285406074238385379371739508655146640321 : Int) * 38280409413429829967684631520063272144160806913184606135926504340550280246205161398313921 := rfl
  have hBridge19 : (q11EdgeS001G033082E0LogP3 * (q11EdgeS001G033082E0LogY ^ 2)) = q11EdgeS001G033082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082E0LogY ^ 2) 3 q11EdgeS001G033082E0LogP3 q11EdgeS001G033082E0LogP4 q11EdgeS001G033082E0LogP3_exact hBridge19
theorem q11EdgeS001G033082E0LogP5_exact : (q11EdgeS001G033082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G033082E0LogP5 := by
  have hBridge1 : q11EdgeS001G033082E0LogP5 = N3.frac (6701003156647142144605144633782498596032304716130493005580000408444283904412622419754681197509267244849) (535452212535604939667664407950007230816281093869395273760838988008716368088573771926600741815716547703029188401) := rfl
  have hBridge2 : q11EdgeS001G033082E0LogP4 = N3.frac (18235255721872219858338877020390712700161276285406074238385379371739508655146640321) (38280409413429829967684631520063272144160806913184606135926504340550280246205161398313921) := rfl
  have hBridge3 : q11EdgeS001G033082E0LogY = N3.frac (-19169641113) (118269312359) := rfl
  have hInt4 : (118269312359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (118269312359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13987630245870710144881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19169641113 : Int) * (-19169641113 : Int) * (13987630245870710144881 : Int) = (367475140401219878769 : Int) * 118269312359 * 118269312359 := rfl
  have hBridge8 : (q11EdgeS001G033082E0LogY * q11EdgeS001G033082E0LogY) = N3.frac (367475140401219878769) (13987630245870710144881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082E0LogY ^ 2) = (q11EdgeS001G033082E0LogY * q11EdgeS001G033082E0LogY) := pow_two q11EdgeS001G033082E0LogY
  have hBridge10 : (q11EdgeS001G033082E0LogY ^ 2) = N3.frac (367475140401219878769) (13987630245870710144881) := hBridge9.trans hBridge8
  have hInt11 : (38280409413429829967684631520063272144160806913184606135926504340550280246205161398313921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13987630245870710144881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (535452212535604939667664407950007230816281093869395273760838988008716368088573771926600741815716547703029188401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18235255721872219858338877020390712700161276285406074238385379371739508655146640321 : Int) * (367475140401219878769 : Int) * (535452212535604939667664407950007230816281093869395273760838988008716368088573771926600741815716547703029188401 : Int) = (6701003156647142144605144633782498596032304716130493005580000408444283904412622419754681197509267244849 : Int) * 38280409413429829967684631520063272144160806913184606135926504340550280246205161398313921 * 13987630245870710144881 := rfl
  have hBridge15 : (q11EdgeS001G033082E0LogP4 * (q11EdgeS001G033082E0LogY ^ 2)) = N3.frac (6701003156647142144605144633782498596032304716130493005580000408444283904412622419754681197509267244849) (535452212535604939667664407950007230816281093869395273760838988008716368088573771926600741815716547703029188401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (535452212535604939667664407950007230816281093869395273760838988008716368088573771926600741815716547703029188401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (535452212535604939667664407950007230816281093869395273760838988008716368088573771926600741815716547703029188401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6701003156647142144605144633782498596032304716130493005580000408444283904412622419754681197509267244849 : Int) * 535452212535604939667664407950007230816281093869395273760838988008716368088573771926600741815716547703029188401 = (6701003156647142144605144633782498596032304716130493005580000408444283904412622419754681197509267244849 : Int) * 535452212535604939667664407950007230816281093869395273760838988008716368088573771926600741815716547703029188401 := rfl
  have hBridge19 : (q11EdgeS001G033082E0LogP4 * (q11EdgeS001G033082E0LogY ^ 2)) = q11EdgeS001G033082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082E0LogY ^ 2) 4 q11EdgeS001G033082E0LogP4 q11EdgeS001G033082E0LogP5 q11EdgeS001G033082E0LogP4_exact hBridge19
theorem q11EdgeS001G033082E0LogP6_exact : (q11EdgeS001G033082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G033082E0LogP6 := by
  have hBridge1 : q11EdgeS001G033082E0LogP6 = N3.frac (2462452075817926164329328456788259198466699608696707178108074793776130614380761113485940590117430252883212502592338419710881) (7489707563281419467020551502540550930371547351178279130253808644954070166895470181663490650255820181402080984048964480640206554725281) := rfl
  have hBridge2 : q11EdgeS001G033082E0LogP5 = N3.frac (6701003156647142144605144633782498596032304716130493005580000408444283904412622419754681197509267244849) (535452212535604939667664407950007230816281093869395273760838988008716368088573771926600741815716547703029188401) := rfl
  have hBridge3 : q11EdgeS001G033082E0LogY = N3.frac (-19169641113) (118269312359) := rfl
  have hInt4 : (118269312359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (118269312359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13987630245870710144881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19169641113 : Int) * (-19169641113 : Int) * (13987630245870710144881 : Int) = (367475140401219878769 : Int) * 118269312359 * 118269312359 := rfl
  have hBridge8 : (q11EdgeS001G033082E0LogY * q11EdgeS001G033082E0LogY) = N3.frac (367475140401219878769) (13987630245870710144881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082E0LogY ^ 2) = (q11EdgeS001G033082E0LogY * q11EdgeS001G033082E0LogY) := pow_two q11EdgeS001G033082E0LogY
  have hBridge10 : (q11EdgeS001G033082E0LogY ^ 2) = N3.frac (367475140401219878769) (13987630245870710144881) := hBridge9.trans hBridge8
  have hInt11 : (535452212535604939667664407950007230816281093869395273760838988008716368088573771926600741815716547703029188401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13987630245870710144881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7489707563281419467020551502540550930371547351178279130253808644954070166895470181663490650255820181402080984048964480640206554725281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6701003156647142144605144633782498596032304716130493005580000408444283904412622419754681197509267244849 : Int) * (367475140401219878769 : Int) * (7489707563281419467020551502540550930371547351178279130253808644954070166895470181663490650255820181402080984048964480640206554725281 : Int) = (2462452075817926164329328456788259198466699608696707178108074793776130614380761113485940590117430252883212502592338419710881 : Int) * 535452212535604939667664407950007230816281093869395273760838988008716368088573771926600741815716547703029188401 * 13987630245870710144881 := rfl
  have hBridge15 : (q11EdgeS001G033082E0LogP5 * (q11EdgeS001G033082E0LogY ^ 2)) = N3.frac (2462452075817926164329328456788259198466699608696707178108074793776130614380761113485940590117430252883212502592338419710881) (7489707563281419467020551502540550930371547351178279130253808644954070166895470181663490650255820181402080984048964480640206554725281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7489707563281419467020551502540550930371547351178279130253808644954070166895470181663490650255820181402080984048964480640206554725281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7489707563281419467020551502540550930371547351178279130253808644954070166895470181663490650255820181402080984048964480640206554725281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2462452075817926164329328456788259198466699608696707178108074793776130614380761113485940590117430252883212502592338419710881 : Int) * 7489707563281419467020551502540550930371547351178279130253808644954070166895470181663490650255820181402080984048964480640206554725281 = (2462452075817926164329328456788259198466699608696707178108074793776130614380761113485940590117430252883212502592338419710881 : Int) * 7489707563281419467020551502540550930371547351178279130253808644954070166895470181663490650255820181402080984048964480640206554725281 := rfl
  have hBridge19 : (q11EdgeS001G033082E0LogP5 * (q11EdgeS001G033082E0LogY ^ 2)) = q11EdgeS001G033082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082E0LogY ^ 2) 5 q11EdgeS001G033082E0LogP5 q11EdgeS001G033082E0LogP6 q11EdgeS001G033082E0LogP5_exact hBridge19
def q11EdgeS001G033082E0LogPositive : QI := ⟨((1926770786377 : Rat) / 1099511627776), ((481692696655 : Rat) / 274877906944)⟩
theorem q11EdgeS001G033082E0LogPositive_exact : logPos q11EdgeS001G033082E0LogArgument q11EdgeS001G033082E0LogK = q11EdgeS001G033082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G033082E0LogArgument q11EdgeS001G033082E0LogK q11EdgeS001G033082E0LogDown q11EdgeS001G033082E0LogUp q11EdgeS001G033082E0LogY q11EdgeS001G033082E0LogH0 q11EdgeS001G033082E0LogP6 q11EdgeS001G033082E0LogPositive
    q11EdgeS001G033082E0LogDown_exact q11EdgeS001G033082E0LogUp_exact q11EdgeS001G033082E0LogY_exact q11EdgeS001G033082E0LogH0_exact q11EdgeS001G033082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082E0LogDown = N3.frac (49549835623) (68719476736) := rfl
  have hBridge5 : q11EdgeS001G033082E0LogUp = N3.frac (792797369969) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G033082E0LogY = N3.frac (-19169641113) (118269312359) := rfl
  have hBridge7 : q11EdgeS001G033082E0LogH0 = N3.frac (29711911569909755841111680846114101332924931530777015791866909387540874051399052510116385882899131323580779004756) (29449871689458271681721542437250397694895460162816740056846144340479400244871557455963040799864410123666605362055) := rfl
  have hBridge8 : q11EdgeS001G033082E0LogP6 = N3.frac (2462452075817926164329328456788259198466699608696707178108074793776130614380761113485940590117430252883212502592338419710881) (7489707563281419467020551502540550930371547351178279130253808644954070166895470181663490650255820181402080984048964480640206554725281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (49549835623 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49549835622 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G033082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (118269312359 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118269312358 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-19169641113 : Int) * 1 < (0 : Int) * 118269312359 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19169641112 rfl
  have hBridge16 : q11EdgeS001G033082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G033082E0LogY) = N3.frac (19169641113) (118269312359) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-19169641113) (118269312359))
  have hInt18 : (118269312359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (29449871689458271681721542437250397694895460162816740056846144340479400244871557455963040799864410123666605362055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3483016073773011381021809333370441442074564757847214027057244061408958235365695316594108259518625125763207567942067081137745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-19169641113 : Int) * (29711911569909755841111680846114101332924931530777015791866909387540874051399052510116385882899131323580779004756 : Int) * (3483016073773011381021809333370441442074564757847214027057244061408958235365695316594108259518625125763207567942067081137745 : Int) = (-569566681576362429271566372772203503200685868015093106759222157219649189183654152167172919235795991452500207586137840133428 : Int) * 118269312359 * 29449871689458271681721542437250397694895460162816740056846144340479400244871557455963040799864410123666605362055 := rfl
  have hBridge22 : (q11EdgeS001G033082E0LogY * q11EdgeS001G033082E0LogH0) = N3.frac (-569566681576362429271566372772203503200685868015093106759222157219649189183654152167172919235795991452500207586137840133428) (3483016073773011381021809333370441442074564757847214027057244061408958235365695316594108259518625125763207567942067081137745) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3483016073773011381021809333370441442074564757847214027057244061408958235365695316594108259518625125763207567942067081137745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3483016073773011381021809333370441442074564757847214027057244061408958235365695316594108259518625125763207567942067081137745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-569566681576362429271566372772203503200685868015093106759222157219649189183654152167172919235795991452500207586137840133428 : Int) * (3483016073773011381021809333370441442074564757847214027057244061408958235365695316594108259518625125763207567942067081137745 : Int) = (-1139133363152724858543132745544407006401371736030186213518444314439298378367308304334345838471591982905000415172275680266856 : Int) * 1 * 3483016073773011381021809333370441442074564757847214027057244061408958235365695316594108259518625125763207567942067081137745 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G033082E0LogY * q11EdgeS001G033082E0LogH0)) = N3.frac (-1139133363152724858543132745544407006401371736030186213518444314439298378367308304334345838471591982905000415172275680266856) (3483016073773011381021809333370441442074564757847214027057244061408958235365695316594108259518625125763207567942067081137745) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (118269312359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7489707563281419467020551502540550930371547351178279130253808644954070166895470181663490650255820181402080984048964480640206554725281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (885802563279294957965956904726415200048060593602662961152078541579487453776963624217329849941381620291978758475101076711332797315083486023047879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19169641113 : Int) * (2462452075817926164329328456788259198466699608696707178108074793776130614380761113485940590117430252883212502592338419710881 : Int) * (885802563279294957965956904726415200048060593602662961152078541579487453776963624217329849941381620291978758475101076711332797315083486023047879 : Int) = (47204322551391510502125888856929057466627671380293410269182764124049909943491387277311745483790572473580017177209709649299153991050553 : Int) * 118269312359 * 7489707563281419467020551502540550930371547351178279130253808644954070166895470181663490650255820181402080984048964480640206554725281 := rfl
  have hBridge32 : ((-q11EdgeS001G033082E0LogY) * q11EdgeS001G033082E0LogP6) = N3.frac (47204322551391510502125888856929057466627671380293410269182764124049909943491387277311745483790572473580017177209709649299153991050553) (885802563279294957965956904726415200048060593602662961152078541579487453776963624217329849941381620291978758475101076711332797315083486023047879) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (118269312359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (118269312359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (13987630245870710144881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-19169641113 : Int) * (-19169641113 : Int) * (13987630245870710144881 : Int) = (367475140401219878769 : Int) * 118269312359 * 118269312359 := rfl
  have hBridge37 : (q11EdgeS001G033082E0LogY * q11EdgeS001G033082E0LogY) = N3.frac (367475140401219878769) (13987630245870710144881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G033082E0LogY ^ 2) = (q11EdgeS001G033082E0LogY * q11EdgeS001G033082E0LogY) := pow_two q11EdgeS001G033082E0LogY
  have hBridge39 : (q11EdgeS001G033082E0LogY ^ 2) = N3.frac (367475140401219878769) (13987630245870710144881) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (13987630245870710144881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (13987630245870710144881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 13987630245870710144881 - (367475140401219878769 : Int) * 1) * (13987630245870710144881 : Int) = (13620155105469490266112 : Int) * 1 * 13987630245870710144881 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G033082E0LogY ^ 2)) = N3.frac (13620155105469490266112) (13987630245870710144881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (885802563279294957965956904726415200048060593602662961152078541579487453776963624217329849941381620291978758475101076711332797315083486023047879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (13987630245870710144881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (862531257447850540287188382643665431886822888213824025130174476073292376087201637813933982684162669554504637181740310683318548437471636286865408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (13620155105469490266112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (47204322551391510502125888856929057466627671380293410269182764124049909943491387277311745483790572473580017177209709649299153991050553 : Int) * 13987630245870710144881 * (862531257447850540287188382643665431886822888213824025130174476073292376087201637813933982684162669554504637181740310683318548437471636286865408 : Int) = (47204322551391510502125888856929057466627671380293410269182764124049909943491387277311745483790572473580017177209709649299153991050553 : Int) * 885802563279294957965956904726415200048060593602662961152078541579487453776963624217329849941381620291978758475101076711332797315083486023047879 * (13620155105469490266112 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G033082E0LogY) * q11EdgeS001G033082E0LogP6) / ((1 : Rat) - (q11EdgeS001G033082E0LogY ^ 2))) = N3.frac (47204322551391510502125888856929057466627671380293410269182764124049909943491387277311745483790572473580017177209709649299153991050553) (862531257447850540287188382643665431886822888213824025130174476073292376087201637813933982684162669554504637181740310683318548437471636286865408) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (862531257447850540287188382643665431886822888213824025130174476073292376087201637813933982684162669554504637181740310683318548437471636286865408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (431265628723925270143594191321832715943411444106912012565087238036646188043600818906966991342081334777252318590870155341659274218735818143432704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (47204322551391510502125888856929057466627671380293410269182764124049909943491387277311745483790572473580017177209709649299153991050553 : Int) * (431265628723925270143594191321832715943411444106912012565087238036646188043600818906966991342081334777252318590870155341659274218735818143432704 : Int) = (47204322551391510502125888856929057466627671380293410269182764124049909943491387277311745483790572473580017177209709649299153991050553 : Int) * 1 * 862531257447850540287188382643665431886822888213824025130174476073292376087201637813933982684162669554504637181740310683318548437471636286865408 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G033082E0LogY) * q11EdgeS001G033082E0LogP6) / ((1 : Rat) - (q11EdgeS001G033082E0LogY ^ 2)))) = N3.frac (47204322551391510502125888856929057466627671380293410269182764124049909943491387277311745483790572473580017177209709649299153991050553) (431265628723925270143594191321832715943411444106912012565087238036646188043600818906966991342081334777252318590870155341659274218735818143432704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS001G033082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G033082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G033082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G033082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((792797369969 : Int) * 68719476736 - (49549835623 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS001G033082E0LogUp - q11EdgeS001G033082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (792797369968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (49549835623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (792797369968 : Int) = (1 : Int) * 1099511627776 * (49549835623 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G033082E0LogUp - q11EdgeS001G033082E0LogDown) / q11EdgeS001G033082E0LogDown) = N3.frac (1) (792797369968) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3483016073773011381021809333370441442074564757847214027057244061408958235365695316594108259518625125763207567942067081137745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (431265628723925270143594191321832715943411444106912012565087238036646188043600818906966991342081334777252318590870155341659274218735818143432704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (23719609579815889857897680522700799376887629425880160691079798092015540342398045039883184523814473412748877522497858543791260082030469997888798720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1139133363152724858543132745544407006401371736030186213518444314439298378367308304334345838471591982905000415172275680266856 : Int) * 431265628723925270143594191321832715943411444106912012565087238036646188043600818906966991342081334777252318590870155341659274218735818143432704 - (47204322551391510502125888856929057466627671380293410269182764124049909943491387277311745483790572473580017177209709649299153991050553 : Int) * 3483016073773011381021809333370441442074564757847214027057244061408958235365695316594108259518625125763207567942067081137745) * (23719609579815889857897680522700799376887629425880160691079798092015540342398045039883184523814473412748877522497858543791260082030469997888798720 : Int) = (-7757586548573845941601674405644250908016696039285957172908391007214213573694782729951312169540865228691522297117973175140868381787949494814572351 : Int) * 3483016073773011381021809333370441442074564757847214027057244061408958235365695316594108259518625125763207567942067081137745 * 431265628723925270143594191321832715943411444106912012565087238036646188043600818906966991342081334777252318590870155341659274218735818143432704 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G033082E0LogY * q11EdgeS001G033082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G033082E0LogY) * q11EdgeS001G033082E0LogP6) / ((1 : Rat) - (q11EdgeS001G033082E0LogY ^ 2))))) = N3.frac (-7757586548573845941601674405644250908016696039285957172908391007214213573694782729951312169540865228691522297117973175140868381787949494814572351) (23719609579815889857897680522700799376887629425880160691079798092015540342398045039883184523814473412748877522497858543791260082030469997888798720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G033082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (23719609579815889857897680522700799376887629425880160691079798092015540342398045039883184523814473412748877522497858543791260082030469997888798720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2262078245145405755796211292524414003075373594844833439929942902757219347228817466724699451810309735560310127496515135172964103892371177472000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7757586548573845941601674405644250908016696039285957172908391007214213573694782729951312169540865228691522297117973175140868381787949494814572351 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 23719609579815889857897680522700799376887629425880160691079798092015540342398045039883184523814473412748877522497858543791260082030469997888798720) * (2262078245145405755796211292524414003075373594844833439929942902757219347228817466724699451810309735560310127496515135172964103892371177472000000000000000000000 : Int) = (3964038368618232093547515578845007987186479253752646770662341169101783525776683737121801074758905947701631791319859406702622057418756473274013994392029286202097 : Int) * 23719609579815889857897680522700799376887629425880160691079798092015540342398045039883184523814473412748877522497858543791260082030469997888798720 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G033082E0LogY * q11EdgeS001G033082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G033082E0LogY) * q11EdgeS001G033082E0LogP6) / ((1 : Rat) - (q11EdgeS001G033082E0LogY ^ 2))))) + ((q11EdgeS001G033082E0LogK : Rat) * L2.lo)) = N3.frac (3964038368618232093547515578845007987186479253752646770662341169101783525776683737121801074758905947701631791319859406702622057418756473274013994392029286202097) (2262078245145405755796211292524414003075373594844833439929942902757219347228817466724699451810309735560310127496515135172964103892371177472000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3483016073773011381021809333370441442074564757847214027057244061408958235365695316594108259518625125763207567942067081137745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (431265628723925270143594191321832715943411444106912012565087238036646188043600818906966991342081334777252318590870155341659274218735818143432704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (23719609579815889857897680522700799376887629425880160691079798092015540342398045039883184523814473412748877522497858543791260082030469997888798720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1139133363152724858543132745544407006401371736030186213518444314439298378367308304334345838471591982905000415172275680266856 : Int) * 431265628723925270143594191321832715943411444106912012565087238036646188043600818906966991342081334777252318590870155341659274218735818143432704 + (47204322551391510502125888856929057466627671380293410269182764124049909943491387277311745483790572473580017177209709649299153991050553 : Int) * 3483016073773011381021809333370441442074564757847214027057244061408958235365695316594108259518625125763207567942067081137745) * (23719609579815889857897680522700799376887629425880160691079798092015540342398045039883184523814473412748877522497858543791260082030469997888798720 : Int) = (-7757586543381370460948608250410403133754499717956913321076115877604109520049292636167259569036573225474559325024171285647800320365042555799011521 : Int) * 3483016073773011381021809333370441442074564757847214027057244061408958235365695316594108259518625125763207567942067081137745 * 431265628723925270143594191321832715943411444106912012565087238036646188043600818906966991342081334777252318590870155341659274218735818143432704 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G033082E0LogY * q11EdgeS001G033082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G033082E0LogY) * q11EdgeS001G033082E0LogP6) / ((1 : Rat) - (q11EdgeS001G033082E0LogY ^ 2))))) = N3.frac (-7757586543381370460948608250410403133754499717956913321076115877604109520049292636167259569036573225474559325024171285647800320365042555799011521) (23719609579815889857897680522700799376887629425880160691079798092015540342398045039883184523814473412748877522497858543791260082030469997888798720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (23719609579815889857897680522700799376887629425880160691079798092015540342398045039883184523814473412748877522497858543791260082030469997888798720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (792797369968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (23719609579815889857897680522700799376887629425880160691079798092015540342398045039883184523814473412748877522497858543791260082030469997888798720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7757586543381370460948608250410403133754499717956913321076115877604109520049292636167259569036573225474559325024171285647800320365042555799011521 : Int) * 792797369968 + (1 : Int) * 23719609579815889857897680522700799376887629425880160691079798092015540342398045039883184523814473412748877522497858543791260082030469997888798720) * (23719609579815889857897680522700799376887629425880160691079798092015540342398045039883184523814473412748877522497858543791260082030469997888798720 : Int) = (-7757586543351451580692013435992554201455352503063326653019339990382262875322009253562608505066429103312727373788097558559058568092792969306636481 : Int) * 23719609579815889857897680522700799376887629425880160691079798092015540342398045039883184523814473412748877522497858543791260082030469997888798720 * 792797369968 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G033082E0LogY * q11EdgeS001G033082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G033082E0LogY) * q11EdgeS001G033082E0LogP6) / ((1 : Rat) - (q11EdgeS001G033082E0LogY ^ 2))))) + ((q11EdgeS001G033082E0LogUp - q11EdgeS001G033082E0LogDown) / q11EdgeS001G033082E0LogDown)) = N3.frac (-7757586543351451580692013435992554201455352503063326653019339990382262875322009253562608505066429103312727373788097558559058568092792969306636481) (23719609579815889857897680522700799376887629425880160691079798092015540342398045039883184523814473412748877522497858543791260082030469997888798720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G033082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (23719609579815889857897680522700799376887629425880160691079798092015540342398045039883184523814473412748877522497858543791260082030469997888798720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2262078245145405755796211292524414003075373594844833439929942902757219347228817466724699451810309735560310127496515135172964103892371177472000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7757586543351451580692013435992554201455352503063326653019339990382262875322009253562608505066429103312727373788097558559058568092792969306636481 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 23719609579815889857897680522700799376887629425880160691079798092015540342398045039883184523814473412748877522497858543791260082030469997888798720) * (2262078245145405755796211292524414003075373594844833439929942902757219347228817466724699451810309735560310127496515135172964103892371177472000000000000000000000 : Int) = (3964038369116278430768739390794847042832902267229088432308203167193442230576909268763260567013318623606711106209893036770452757936663625558570349891877786453263 : Int) * 23719609579815889857897680522700799376887629425880160691079798092015540342398045039883184523814473412748877522497858543791260082030469997888798720 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G033082E0LogY * q11EdgeS001G033082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G033082E0LogY) * q11EdgeS001G033082E0LogP6) / ((1 : Rat) - (q11EdgeS001G033082E0LogY ^ 2))))) + ((q11EdgeS001G033082E0LogUp - q11EdgeS001G033082E0LogDown) / q11EdgeS001G033082E0LogDown)) + ((q11EdgeS001G033082E0LogK : Rat) * L2.hi)) = N3.frac (3964038369116278430768739390794847042832902267229088432308203167193442230576909268763260567013318623606711106209893036770452757936663625558570349891877786453263) (2262078245145405755796211292524414003075373594844833439929942902757219347228817466724699451810309735560310127496515135172964103892371177472000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2262078245145405755796211292524414003075373594844833439929942902757219347228817466724699451810309735560310127496515135172964103892371177472000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1926770786377 : Int) * 2262078245145405755796211292524414003075373594844833439929942902757219347228817466724699451810309735560310127496515135172964103892371177472000000000000000000000 ≤ (3964038368618232093547515578845007987186479253752646770662341169101783525776683737121801074758905947701631791319859406702622057418756473274013994392029286202097 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 834254283585102642080851826479077009785286929898421967923317077554744352996183551499639888831431779031766414771084753121926614353300156439855951931049374646272 rfl
  have hInt115 : (3964038368618232093547515578845007987186479253752646770662341169101783525776683737121801074758905947701631791319859406702622057418756473274013994392029286202097 : Int) * 1099511627776 < ((1926770786377 : Int)+1) * 2262078245145405755796211292524414003075373594844833439929942902757219347228817466724699451810309735560310127496515135172964103892371177472000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1427823961560303113715359466045336993290086664946411472006625825202474994232633915225059562978877956528543712725430382051037489539071021032144048068950625353727 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G033082E0LogY * q11EdgeS001G033082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G033082E0LogY) * q11EdgeS001G033082E0LogP6) / ((1 : Rat) - (q11EdgeS001G033082E0LogY ^ 2))))) + ((q11EdgeS001G033082E0LogK : Rat) * L2.lo))) = N3.frac (1926770786377) 1099511627776 := root129_rdn_cert (1926770786377 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2262078245145405755796211292524414003075373594844833439929942902757219347228817466724699451810309735560310127496515135172964103892371177472000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1926770786620 : Int)-1) * 2262078245145405755796211292524414003075373594844833439929942902757219347228817466724699451810309735560310127496515135172964103892371177472000000000000000000000 < (3964038369116278430768739390794847042832902267229088432308203167193442230576909268763260567013318623606711106209893036770452757936663625558570349891877786453263 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1019057904379319831176979570588099724894433001992682281296602773043501510638476141138117753978167354564466595877172860895072717624750789860410584482922876633087 rfl
  have hInt119 : (3964038369116278430768739390794847042832902267229088432308203167193442230576909268763260567013318623606711106209893036770452757936663625558570349891877786453263 : Int) * 1099511627776 ≤ (1926770786620 : Int) * 2262078245145405755796211292524414003075373594844833439929942902757219347228817466724699451810309735560310127496515135172964103892371177472000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1243020340766085924619231721936314278180940592852151158633340129713717836590341325586581697832142380995843531619342274277891386267620387611589415517077123366912 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G033082E0LogY * q11EdgeS001G033082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G033082E0LogY) * q11EdgeS001G033082E0LogP6) / ((1 : Rat) - (q11EdgeS001G033082E0LogY ^ 2))))) + ((q11EdgeS001G033082E0LogUp - q11EdgeS001G033082E0LogDown) / q11EdgeS001G033082E0LogDown)) + ((q11EdgeS001G033082E0LogK : Rat) * L2.hi))) = N3.frac (1926770786620) 1099511627776 := root129_rup_cert (1926770786620 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G033082E0LogPositive.lo = N3.frac (1926770786377) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G033082E0LogPositive.hi = N3.frac (481692696655) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1926770786377 : Int) * 1099511627776 = (1926770786377 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G033082E0LogY * q11EdgeS001G033082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G033082E0LogY) * q11EdgeS001G033082E0LogP6) / ((1 : Rat) - (q11EdgeS001G033082E0LogY ^ 2))))) + ((q11EdgeS001G033082E0LogK : Rat) * L2.lo))) = q11EdgeS001G033082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1926770786620 : Int) * 274877906944 = (481692696655 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G033082E0LogY * q11EdgeS001G033082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G033082E0LogY) * q11EdgeS001G033082E0LogP6) / ((1 : Rat) - (q11EdgeS001G033082E0LogY ^ 2))))) + ((q11EdgeS001G033082E0LogUp - q11EdgeS001G033082E0LogDown) / q11EdgeS001G033082E0LogDown)) + ((q11EdgeS001G033082E0LogK : Rat) * L2.hi))) = q11EdgeS001G033082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G033082E0LogValue : QI := ⟨((1926770786377 : Rat) / 1099511627776), ((481692696655 : Rat) / 274877906944)⟩
theorem q11EdgeS001G033082E0LogValue_exact : logI q11EdgeS001G033082E0LogArgument = q11EdgeS001G033082E0LogValue := by
  refine q11LogI082_exact q11EdgeS001G033082E0LogArgument q11EdgeS001G033082E0LogK q11EdgeS001G033082E0LogPositive q11EdgeS001G033082E0LogValue q11EdgeS001G033082E0LogK_exact q11EdgeS001G033082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082E0LogArgument = N3.frac (145129003397823363341488900742934003756412241) (25159491064179920738934272409712206025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25159491064179920738934272409712206025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25159491064179920738934272409712206024999999 rfl
  have hInt7 : (0 : Int) * 25159491064179920738934272409712206025000000 < (145129003397823363341488900742934003756412241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145129003397823363341488900742934003756412240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G033082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G033082E0LogPositive.lo = N3.frac (1926770786377) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G033082E0LogPositive.hi = N3.frac (481692696655) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G033082E0LogValue.lo = N3.frac (1926770786377) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G033082E0LogValue.hi = N3.frac (481692696655) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1926770786377 : Int) * 1099511627776 = (1926770786377 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G033082E0LogPositive.lo = q11EdgeS001G033082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (481692696655 : Int) * 274877906944 = (481692696655 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G033082E0LogPositive.hi = q11EdgeS001G033082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G033082E0AtanMagnitude : Rat := ((12029608252774466888329 : Rat) / 646164594050000000000)
def q11EdgeS001G033082E0AtanReduced : Rat := ((646164594050000000000 : Rat) / 12029608252774466888329)
def q11EdgeS001G033082E0AtanRatio : Rat := ((646164594050000000000 : Rat) / 12029608252774466888329)
def q11EdgeS001G033082E0AtanDown : Rat := ((7382466969 : Rat) / 137438953472)
def q11EdgeS001G033082E0AtanUp : Rat := ((59059735753 : Rat) / 1099511627776)
def q11EdgeS001G033082E0AtanIndex : Nat := 0
theorem q11EdgeS001G033082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G033082E0AtanArgument = q11EdgeS001G033082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS001G033082E0AtanArgument = N3.frac (12029608252774466888329) (646164594050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (646164594050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 646164594049999999999 rfl
  have hInt5 : (0 : Int) * 646164594050000000000 ≤ (12029608252774466888329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12029608252774466888329 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G033082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G033082E0AtanMagnitude = N3.frac (12029608252774466888329) (646164594050000000000) := rfl
  have hInt8 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12029608252774466888329 : Int) * 646164594050000000000 = (12029608252774466888329 : Int) * 646164594050000000000 := rfl
  have hBridge11 : q11EdgeS001G033082E0AtanArgument = q11EdgeS001G033082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G033082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS001G033082E0AtanMagnitude = q11EdgeS001G033082E0AtanReduced := by
  have hBridge1 : q11EdgeS001G033082E0AtanMagnitude = N3.frac (12029608252774466888329) (646164594050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (646164594050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 646164594049999999999 rfl
  have hInt5 : (1 : Int) * 646164594050000000000 < (12029608252774466888329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11383443658724466888328 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G033082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12029608252774466888329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12029608252774466888329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 646164594050000000000 * (12029608252774466888329 : Int) = (646164594050000000000 : Int) * 1 * (12029608252774466888329 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G033082E0AtanMagnitude) = N3.frac (646164594050000000000) (12029608252774466888329) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G033082E0AtanReduced = N3.frac (646164594050000000000) (12029608252774466888329) := rfl
  have hInt14 : (12029608252774466888329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12029608252774466888329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (646164594050000000000 : Int) * 12029608252774466888329 = (646164594050000000000 : Int) * 12029608252774466888329 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G033082E0AtanMagnitude) = q11EdgeS001G033082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G033082E0AtanIndex_exact : atIdx q11EdgeS001G033082E0AtanReduced = q11EdgeS001G033082E0AtanIndex := by
  have hBridge1 : q11EdgeS001G033082E0AtanReduced = N3.frac (646164594050000000000) (12029608252774466888329) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (12029608252774466888329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12029608252774466888328 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (646164594050000000000 : Int) * 8 < (1 : Int) * 12029608252774466888329 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6860291500374466888328 rfl
  have hBridge13 : q11EdgeS001G033082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G033082E0AtanIndex]
theorem q11EdgeS001G033082E0AtanRatio_exact : (q11EdgeS001G033082E0AtanReduced - (q11EdgeS001G033082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS001G033082E0AtanReduced * ((q11EdgeS001G033082E0AtanIndex : Rat) / 4)) = q11EdgeS001G033082E0AtanRatio := by
  have hBridge1 : q11EdgeS001G033082E0AtanReduced = N3.frac (646164594050000000000) (12029608252774466888329) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G033082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G033082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G033082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G033082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12029608252774466888329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12029608252774466888329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((646164594050000000000 : Int) * 1 - (0 : Int) * 12029608252774466888329) * (12029608252774466888329 : Int) = (646164594050000000000 : Int) * 12029608252774466888329 * 1 := rfl
  have hBridge16 : (q11EdgeS001G033082E0AtanReduced - ((q11EdgeS001G033082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (646164594050000000000) (12029608252774466888329) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12029608252774466888329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (646164594050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 12029608252774466888329 * 1 := rfl
  have hBridge22 : (q11EdgeS001G033082E0AtanReduced * ((q11EdgeS001G033082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G033082E0AtanReduced * ((q11EdgeS001G033082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12029608252774466888329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12029608252774466888329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (646164594050000000000 : Int) * 1 * (12029608252774466888329 : Int) = (646164594050000000000 : Int) * 12029608252774466888329 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G033082E0AtanReduced - ((q11EdgeS001G033082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G033082E0AtanReduced * ((q11EdgeS001G033082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (646164594050000000000) (12029608252774466888329) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G033082E0AtanRatio = N3.frac (646164594050000000000) (12029608252774466888329) := rfl
  have hInt35 : (12029608252774466888329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12029608252774466888329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (646164594050000000000 : Int) * 12029608252774466888329 = (646164594050000000000 : Int) * 12029608252774466888329 := rfl
  have hBridge38 : ((q11EdgeS001G033082E0AtanReduced - ((q11EdgeS001G033082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G033082E0AtanReduced * ((q11EdgeS001G033082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G033082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G033082E0AtanDown_exact : rdn q11EdgeS001G033082E0AtanRatio = q11EdgeS001G033082E0AtanDown := by
  have hBridge1 : q11EdgeS001G033082E0AtanRatio = N3.frac (646164594050000000000) (12029608252774466888329) := rfl
  have hInt2 : 0 < (12029608252774466888329 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (59059735752 : Int) * 12029608252774466888329 ≤ (646164594050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6195309055415567161592 rfl
  have hInt4 : (646164594050000000000 : Int) * 1099511627776 < ((59059735752 : Int)+1) * 12029608252774466888329 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5834299197358899726736 rfl
  have hBridge5 : (rdn q11EdgeS001G033082E0AtanRatio) = N3.frac (59059735752) 1099511627776 := root129_rdn_cert (59059735752 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G033082E0AtanDown = N3.frac (7382466969) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (59059735752 : Int) * 137438953472 = (7382466969 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G033082E0AtanRatio) = q11EdgeS001G033082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G033082E0AtanUp_exact : rup q11EdgeS001G033082E0AtanRatio = q11EdgeS001G033082E0AtanUp := by
  have hBridge1 : q11EdgeS001G033082E0AtanRatio = N3.frac (646164594050000000000) (12029608252774466888329) := rfl
  have hInt2 : 0 < (12029608252774466888329 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((59059735753 : Int)-1) * 12029608252774466888329 < (646164594050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6195309055415567161591 rfl
  have hInt4 : (646164594050000000000 : Int) * 1099511627776 ≤ (59059735753 : Int) * 12029608252774466888329 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5834299197358899726737 rfl
  have hBridge5 : (rup q11EdgeS001G033082E0AtanRatio) = N3.frac (59059735753) 1099511627776 := root129_rup_cert (59059735753 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G033082E0AtanUp = N3.frac (59059735753) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (59059735753 : Int) * 1099511627776 = (59059735753 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G033082E0AtanRatio) = q11EdgeS001G033082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G033082E0AtanH0 : Rat := ((925000492262195591821571212160170901195302791967426126597574807665829663657344234439820994795921578713847725421133 : Rat) / (385 * 2 ^ 370))
def q11EdgeS001G033082E0AtanH1 : Rat := ((48931498328124143011529788764701587117031539352843798842240574632753446494079513275399774761 : Rat) / (1155 * 2 ^ 296))
def q11EdgeS001G033082E0AtanH2 : Rat := ((517911808053946085601529519988216502915368268629978112934185730716653 : Rat) / (385 * 2 ^ 222))
def q11EdgeS001G033082E0AtanH3 : Rat := ((3916144076832507008958273464930630823468970791 : Rat) / (77 * 2 ^ 148))
def q11EdgeS001G033082E0AtanH4 : Rat := ((207293617879329004979975 : Rat) / (99 * 2 ^ 74))
def q11EdgeS001G033082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G033082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G033082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G033082E0AtanP1 : Rat := ((54500818548376046961 : Rat) / (1 * 2 ^ 74))
def q11EdgeS001G033082E0AtanP2 : Rat := ((2970339222443010562678117076572877335521 : Rat) / (1 * 2 ^ 148))
def q11EdgeS001G033082E0AtanP3 : Rat := ((161885918989490914985106236838384615309339170860556449401681 : Rat) / (1 * 2 ^ 222))
def q11EdgeS001G033082E0AtanP4 : Rat := ((8822915096383348584362459385949171681034297823596187129272531354745640408341441 : Rat) / (1 * 2 ^ 296))
def q11EdgeS001G033082E0AtanP5 : Rat := ((480856094735716642654127049582788461513522510759527316590467510866783016145802812573403265938410801 : Rat) / (1 * 2 ^ 370))
def q11EdgeS001G033082E0AtanP6 : Rat := ((26207050767072015229140029794277360495920075726076401544322629885440089552481241628919147408313396896367951142885625761 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS001G033082E0AtanH6_exact : hsum (-q11EdgeS001G033082E0AtanDown ^ 2) 6 0 = q11EdgeS001G033082E0AtanH6 := by
  have hBridge1 : q11EdgeS001G033082E0AtanDown = N3.frac (7382466969) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7382466969 : Int) * (7382466969 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (54500818548376046961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G033082E0AtanDown * q11EdgeS001G033082E0AtanDown) = N3.frac (54500818548376046961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082E0AtanDown ^ 2) = (q11EdgeS001G033082E0AtanDown * q11EdgeS001G033082E0AtanDown) := pow_two q11EdgeS001G033082E0AtanDown
  have hBridge8 : (q11EdgeS001G033082E0AtanDown ^ 2) = N3.frac (54500818548376046961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082E0AtanDown ^ 2)) = N3.frac (-54500818548376046961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (54500818548376046961) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G033082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G033082E0AtanH5_exact : hsum (-q11EdgeS001G033082E0AtanDown ^ 2) 5 1 = q11EdgeS001G033082E0AtanH5 := by
  have hBridge1 : q11EdgeS001G033082E0AtanDown = N3.frac (7382466969) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7382466969 : Int) * (7382466969 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (54500818548376046961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G033082E0AtanDown * q11EdgeS001G033082E0AtanDown) = N3.frac (54500818548376046961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082E0AtanDown ^ 2) = (q11EdgeS001G033082E0AtanDown * q11EdgeS001G033082E0AtanDown) := pow_two q11EdgeS001G033082E0AtanDown
  have hBridge8 : (q11EdgeS001G033082E0AtanDown ^ 2) = N3.frac (54500818548376046961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082E0AtanDown ^ 2)) = N3.frac (-54500818548376046961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (54500818548376046961) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-54500818548376046961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G033082E0AtanDown ^ 2)) * q11EdgeS001G033082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G033082E0AtanDown ^ 2)) * q11EdgeS001G033082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G033082E0AtanDown ^ 2)) * q11EdgeS001G033082E0AtanH6)) = q11EdgeS001G033082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082E0AtanDown ^ 2) 5 0 q11EdgeS001G033082E0AtanH6 q11EdgeS001G033082E0AtanH5 q11EdgeS001G033082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d9ffcc7a06aac68f : q11EdgeS001G033082E0AtanH4 = N3.frac (207293617879329004979975) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G033082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082E0AtanH4_exact : hsum (-q11EdgeS001G033082E0AtanDown ^ 2) 4 2 = q11EdgeS001G033082E0AtanH4 := by
  have hBridge1 : q11EdgeS001G033082E0AtanDown = N3.frac (7382466969) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7382466969 : Int) * (7382466969 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (54500818548376046961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G033082E0AtanDown * q11EdgeS001G033082E0AtanDown) = N3.frac (54500818548376046961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082E0AtanDown ^ 2) = (q11EdgeS001G033082E0AtanDown * q11EdgeS001G033082E0AtanDown) := pow_two q11EdgeS001G033082E0AtanDown
  have hBridge8 : (q11EdgeS001G033082E0AtanDown ^ 2) = N3.frac (54500818548376046961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082E0AtanDown ^ 2)) = N3.frac (-54500818548376046961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (54500818548376046961) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082E0AtanH4 = N3.frac (207293617879329004979975) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_d9ffcc7a06aac68f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-54500818548376046961 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-54500818548376046961 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G033082E0AtanDown ^ 2)) * q11EdgeS001G033082E0AtanH5) = N3.frac (-54500818548376046961) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-54500818548376046961 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207293617879329004979975 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G033082E0AtanDown ^ 2)) * q11EdgeS001G033082E0AtanH5)) = N3.frac (207293617879329004979975) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207293617879329004979975 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207293617879329004979975 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G033082E0AtanDown ^ 2)) * q11EdgeS001G033082E0AtanH5)) = q11EdgeS001G033082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082E0AtanDown ^ 2) 4 1 q11EdgeS001G033082E0AtanH5 q11EdgeS001G033082E0AtanH4 q11EdgeS001G033082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4840f8ccd7d3fd15 : q11EdgeS001G033082E0AtanH3 = N3.frac (3916144076832507008958273464930630823468970791) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G033082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082E0AtanH3_exact : hsum (-q11EdgeS001G033082E0AtanDown ^ 2) 3 3 = q11EdgeS001G033082E0AtanH3 := by
  have hBridge1 : q11EdgeS001G033082E0AtanDown = N3.frac (7382466969) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7382466969 : Int) * (7382466969 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (54500818548376046961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G033082E0AtanDown * q11EdgeS001G033082E0AtanDown) = N3.frac (54500818548376046961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082E0AtanDown ^ 2) = (q11EdgeS001G033082E0AtanDown * q11EdgeS001G033082E0AtanDown) := pow_two q11EdgeS001G033082E0AtanDown
  have hBridge8 : (q11EdgeS001G033082E0AtanDown ^ 2) = N3.frac (54500818548376046961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082E0AtanDown ^ 2)) = N3.frac (-54500818548376046961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (54500818548376046961) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082E0AtanH3 = N3.frac (3916144076832507008958273464930630823468970791) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_4840f8ccd7d3fd15
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082E0AtanH4 = N3.frac (207293617879329004979975) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_d9ffcc7a06aac68f
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-54500818548376046961 : Int) * (207293617879329004979975 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-1255296872697523421716135865068685940511775 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082E0AtanDown ^ 2)) * q11EdgeS001G033082E0AtanH4) = N3.frac (-1255296872697523421716135865068685940511775) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-1255296872697523421716135865068685940511775 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3916144076832507008958273464930630823468970791 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G033082E0AtanDown ^ 2)) * q11EdgeS001G033082E0AtanH4)) = N3.frac (3916144076832507008958273464930630823468970791) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3916144076832507008958273464930630823468970791 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3916144076832507008958273464930630823468970791 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G033082E0AtanDown ^ 2)) * q11EdgeS001G033082E0AtanH4)) = q11EdgeS001G033082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082E0AtanDown ^ 2) 3 2 q11EdgeS001G033082E0AtanH4 q11EdgeS001G033082E0AtanH3 q11EdgeS001G033082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fc44fcbffb4d74e4 : q11EdgeS001G033082E0AtanH2 = N3.frac (517911808053946085601529519988216502915368268629978112934185730716653) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G033082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082E0AtanH2_exact : hsum (-q11EdgeS001G033082E0AtanDown ^ 2) 2 4 = q11EdgeS001G033082E0AtanH2 := by
  have hBridge1 : q11EdgeS001G033082E0AtanDown = N3.frac (7382466969) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7382466969 : Int) * (7382466969 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (54500818548376046961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G033082E0AtanDown * q11EdgeS001G033082E0AtanDown) = N3.frac (54500818548376046961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082E0AtanDown ^ 2) = (q11EdgeS001G033082E0AtanDown * q11EdgeS001G033082E0AtanDown) := pow_two q11EdgeS001G033082E0AtanDown
  have hBridge8 : (q11EdgeS001G033082E0AtanDown ^ 2) = N3.frac (54500818548376046961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082E0AtanDown ^ 2)) = N3.frac (-54500818548376046961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (54500818548376046961) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082E0AtanH2 = N3.frac (517911808053946085601529519988216502915368268629978112934185730716653) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_fc44fcbffb4d74e4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082E0AtanH3 = N3.frac (3916144076832507008958273464930630823468970791) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_4840f8ccd7d3fd15
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-54500818548376046961 : Int) * (3916144076832507008958273464930630823468970791 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-213433057740746089162104087382277510429352300785581465411753316151 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082E0AtanDown ^ 2)) * q11EdgeS001G033082E0AtanH3) = N3.frac (-213433057740746089162104087382277510429352300785581465411753316151) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-213433057740746089162104087382277510429352300785581465411753316151 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (517911808053946085601529519988216502915368268629978112934185730716653 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G033082E0AtanDown ^ 2)) * q11EdgeS001G033082E0AtanH3)) = N3.frac (517911808053946085601529519988216502915368268629978112934185730716653) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (517911808053946085601529519988216502915368268629978112934185730716653 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (517911808053946085601529519988216502915368268629978112934185730716653 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G033082E0AtanDown ^ 2)) * q11EdgeS001G033082E0AtanH3)) = q11EdgeS001G033082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082E0AtanDown ^ 2) 2 3 q11EdgeS001G033082E0AtanH3 q11EdgeS001G033082E0AtanH2 q11EdgeS001G033082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_224231e2044b7894 : q11EdgeS001G033082E0AtanH1 = N3.frac (48931498328124143011529788764701587117031539352843798842240574632753446494079513275399774761) (((1155 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G033082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082E0AtanH1_exact : hsum (-q11EdgeS001G033082E0AtanDown ^ 2) 1 5 = q11EdgeS001G033082E0AtanH1 := by
  have hBridge1 : q11EdgeS001G033082E0AtanDown = N3.frac (7382466969) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7382466969 : Int) * (7382466969 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (54500818548376046961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G033082E0AtanDown * q11EdgeS001G033082E0AtanDown) = N3.frac (54500818548376046961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082E0AtanDown ^ 2) = (q11EdgeS001G033082E0AtanDown * q11EdgeS001G033082E0AtanDown) := pow_two q11EdgeS001G033082E0AtanDown
  have hBridge8 : (q11EdgeS001G033082E0AtanDown ^ 2) = N3.frac (54500818548376046961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082E0AtanDown ^ 2)) = N3.frac (-54500818548376046961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (54500818548376046961) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082E0AtanH1 = N3.frac (48931498328124143011529788764701587117031539352843798842240574632753446494079513275399774761) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_224231e2044b7894
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082E0AtanH2 = N3.frac (517911808053946085601529519988216502915368268629978112934185730716653) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_fc44fcbffb4d74e4
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-54500818548376046961 : Int) * (517911808053946085601529519988216502915368268629978112934185730716653 : Int) * (((385 * 2 ^ 296 : Nat) : Int) : Int) = (-28226617474809479768228537549691627756472956580930729563851643278784510491925405712741533 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082E0AtanDown ^ 2)) * q11EdgeS001G033082E0AtanH2) = N3.frac (-28226617474809479768228537549691627756472956580930729563851643278784510491925405712741533) (((385 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 296 : Nat) : Int) + (-28226617474809479768228537549691627756472956580930729563851643278784510491925405712741533 : Int) * 3) * (((1155 * 2 ^ 296 : Nat) : Int) : Int) = (48931498328124143011529788764701587117031539352843798842240574632753446494079513275399774761 : Int) * 3 * ((385 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G033082E0AtanDown ^ 2)) * q11EdgeS001G033082E0AtanH2)) = N3.frac (48931498328124143011529788764701587117031539352843798842240574632753446494079513275399774761) (((1155 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (48931498328124143011529788764701587117031539352843798842240574632753446494079513275399774761 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) = (48931498328124143011529788764701587117031539352843798842240574632753446494079513275399774761 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G033082E0AtanDown ^ 2)) * q11EdgeS001G033082E0AtanH2)) = q11EdgeS001G033082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082E0AtanDown ^ 2) 1 4 q11EdgeS001G033082E0AtanH2 q11EdgeS001G033082E0AtanH1 q11EdgeS001G033082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c2b7a33bda377e37 : q11EdgeS001G033082E0AtanH0 = N3.frac (925000492262195591821571212160170901195302791967426126597574807665829663657344234439820994795921578713847725421133) (((385 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G033082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082E0AtanH0_exact : hsum (-q11EdgeS001G033082E0AtanDown ^ 2) 0 6 = q11EdgeS001G033082E0AtanH0 := by
  have hBridge1 : q11EdgeS001G033082E0AtanDown = N3.frac (7382466969) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7382466969 : Int) * (7382466969 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (54500818548376046961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G033082E0AtanDown * q11EdgeS001G033082E0AtanDown) = N3.frac (54500818548376046961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082E0AtanDown ^ 2) = (q11EdgeS001G033082E0AtanDown * q11EdgeS001G033082E0AtanDown) := pow_two q11EdgeS001G033082E0AtanDown
  have hBridge8 : (q11EdgeS001G033082E0AtanDown ^ 2) = N3.frac (54500818548376046961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082E0AtanDown ^ 2)) = N3.frac (-54500818548376046961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (54500818548376046961) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082E0AtanH0 = N3.frac (925000492262195591821571212160170901195302791967426126597574807665829663657344234439820994795921578713847725421133) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_c2b7a33bda377e37
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082E0AtanH1 = N3.frac (48931498328124143011529788764701587117031539352843798842240574632753446494079513275399774761) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_224231e2044b7894
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-54500818548376046961 : Int) * (48931498328124143011529788764701587117031539352843798842240574632753446494079513275399774761 : Int) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (-888935570560419941577618318057328477286296114189899230067584951028422403838998311307698327289634769462319517107 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082E0AtanDown ^ 2)) * q11EdgeS001G033082E0AtanH1) = N3.frac (-888935570560419941577618318057328477286296114189899230067584951028422403838998311307698327289634769462319517107) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 370 : Nat) : Int) + (-888935570560419941577618318057328477286296114189899230067584951028422403838998311307698327289634769462319517107 : Int) * 1) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (925000492262195591821571212160170901195302791967426126597574807665829663657344234439820994795921578713847725421133 : Int) * 1 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G033082E0AtanDown ^ 2)) * q11EdgeS001G033082E0AtanH1)) = N3.frac (925000492262195591821571212160170901195302791967426126597574807665829663657344234439820994795921578713847725421133) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (925000492262195591821571212160170901195302791967426126597574807665829663657344234439820994795921578713847725421133 : Int) * ((385 * 2 ^ 370 : Nat) : Int) = (925000492262195591821571212160170901195302791967426126597574807665829663657344234439820994795921578713847725421133 : Int) * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G033082E0AtanDown ^ 2)) * q11EdgeS001G033082E0AtanH1)) = q11EdgeS001G033082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082E0AtanDown ^ 2) 0 5 q11EdgeS001G033082E0AtanH1 q11EdgeS001G033082E0AtanH0 q11EdgeS001G033082E0AtanH1_exact hBridge33
theorem q11EdgeS001G033082E0AtanP0_exact : (q11EdgeS001G033082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G033082E0AtanP0 := by
  have hBridge1 : q11EdgeS001G033082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G033082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c03f8af809d2b03e : q11EdgeS001G033082E0AtanP1 = N3.frac (54500818548376046961) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G033082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082E0AtanP1_exact : (q11EdgeS001G033082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G033082E0AtanP1 := by
  have hBridge1 : q11EdgeS001G033082E0AtanP1 = N3.frac (54500818548376046961) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_c03f8af809d2b03e
  have hBridge2 : q11EdgeS001G033082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G033082E0AtanDown = N3.frac (7382466969) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7382466969 : Int) * (7382466969 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (54500818548376046961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G033082E0AtanDown * q11EdgeS001G033082E0AtanDown) = N3.frac (54500818548376046961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082E0AtanDown ^ 2) = (q11EdgeS001G033082E0AtanDown * q11EdgeS001G033082E0AtanDown) := pow_two q11EdgeS001G033082E0AtanDown
  have hBridge10 : (q11EdgeS001G033082E0AtanDown ^ 2) = N3.frac (54500818548376046961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (54500818548376046961 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (54500818548376046961 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082E0AtanP0 * (q11EdgeS001G033082E0AtanDown ^ 2)) = N3.frac (54500818548376046961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54500818548376046961 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (54500818548376046961 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082E0AtanP0 * (q11EdgeS001G033082E0AtanDown ^ 2)) = q11EdgeS001G033082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082E0AtanDown ^ 2) 0 q11EdgeS001G033082E0AtanP0 q11EdgeS001G033082E0AtanP1 q11EdgeS001G033082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_32795b6d2a3b2dec : q11EdgeS001G033082E0AtanP2 = N3.frac (2970339222443010562678117076572877335521) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G033082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082E0AtanP2_exact : (q11EdgeS001G033082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G033082E0AtanP2 := by
  have hBridge1 : q11EdgeS001G033082E0AtanP2 = N3.frac (2970339222443010562678117076572877335521) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_32795b6d2a3b2dec
  have hBridge2 : q11EdgeS001G033082E0AtanP1 = N3.frac (54500818548376046961) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_c03f8af809d2b03e
  have hBridge3 : q11EdgeS001G033082E0AtanDown = N3.frac (7382466969) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7382466969 : Int) * (7382466969 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (54500818548376046961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G033082E0AtanDown * q11EdgeS001G033082E0AtanDown) = N3.frac (54500818548376046961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082E0AtanDown ^ 2) = (q11EdgeS001G033082E0AtanDown * q11EdgeS001G033082E0AtanDown) := pow_two q11EdgeS001G033082E0AtanDown
  have hBridge10 : (q11EdgeS001G033082E0AtanDown ^ 2) = N3.frac (54500818548376046961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (54500818548376046961 : Int) * (54500818548376046961 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (2970339222443010562678117076572877335521 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082E0AtanP1 * (q11EdgeS001G033082E0AtanDown ^ 2)) = N3.frac (2970339222443010562678117076572877335521) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2970339222443010562678117076572877335521 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (2970339222443010562678117076572877335521 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082E0AtanP1 * (q11EdgeS001G033082E0AtanDown ^ 2)) = q11EdgeS001G033082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082E0AtanDown ^ 2) 1 q11EdgeS001G033082E0AtanP1 q11EdgeS001G033082E0AtanP2 q11EdgeS001G033082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f8d118d9c834f57f : q11EdgeS001G033082E0AtanP3 = N3.frac (161885918989490914985106236838384615309339170860556449401681) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G033082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082E0AtanP3_exact : (q11EdgeS001G033082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G033082E0AtanP3 := by
  have hBridge1 : q11EdgeS001G033082E0AtanP3 = N3.frac (161885918989490914985106236838384615309339170860556449401681) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_f8d118d9c834f57f
  have hBridge2 : q11EdgeS001G033082E0AtanP2 = N3.frac (2970339222443010562678117076572877335521) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_32795b6d2a3b2dec
  have hBridge3 : q11EdgeS001G033082E0AtanDown = N3.frac (7382466969) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7382466969 : Int) * (7382466969 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (54500818548376046961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G033082E0AtanDown * q11EdgeS001G033082E0AtanDown) = N3.frac (54500818548376046961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082E0AtanDown ^ 2) = (q11EdgeS001G033082E0AtanDown * q11EdgeS001G033082E0AtanDown) := pow_two q11EdgeS001G033082E0AtanDown
  have hBridge10 : (q11EdgeS001G033082E0AtanDown ^ 2) = N3.frac (54500818548376046961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2970339222443010562678117076572877335521 : Int) * (54500818548376046961 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (161885918989490914985106236838384615309339170860556449401681 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082E0AtanP2 * (q11EdgeS001G033082E0AtanDown ^ 2)) = N3.frac (161885918989490914985106236838384615309339170860556449401681) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (161885918989490914985106236838384615309339170860556449401681 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (161885918989490914985106236838384615309339170860556449401681 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082E0AtanP2 * (q11EdgeS001G033082E0AtanDown ^ 2)) = q11EdgeS001G033082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082E0AtanDown ^ 2) 2 q11EdgeS001G033082E0AtanP2 q11EdgeS001G033082E0AtanP3 q11EdgeS001G033082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_47bedbccc2d466b0 : q11EdgeS001G033082E0AtanP4 = N3.frac (8822915096383348584362459385949171681034297823596187129272531354745640408341441) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G033082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082E0AtanP4_exact : (q11EdgeS001G033082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G033082E0AtanP4 := by
  have hBridge1 : q11EdgeS001G033082E0AtanP4 = N3.frac (8822915096383348584362459385949171681034297823596187129272531354745640408341441) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_47bedbccc2d466b0
  have hBridge2 : q11EdgeS001G033082E0AtanP3 = N3.frac (161885918989490914985106236838384615309339170860556449401681) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_f8d118d9c834f57f
  have hBridge3 : q11EdgeS001G033082E0AtanDown = N3.frac (7382466969) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7382466969 : Int) * (7382466969 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (54500818548376046961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G033082E0AtanDown * q11EdgeS001G033082E0AtanDown) = N3.frac (54500818548376046961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082E0AtanDown ^ 2) = (q11EdgeS001G033082E0AtanDown * q11EdgeS001G033082E0AtanDown) := pow_two q11EdgeS001G033082E0AtanDown
  have hBridge10 : (q11EdgeS001G033082E0AtanDown ^ 2) = N3.frac (54500818548376046961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (161885918989490914985106236838384615309339170860556449401681 : Int) * (54500818548376046961 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (8822915096383348584362459385949171681034297823596187129272531354745640408341441 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082E0AtanP3 * (q11EdgeS001G033082E0AtanDown ^ 2)) = N3.frac (8822915096383348584362459385949171681034297823596187129272531354745640408341441) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8822915096383348584362459385949171681034297823596187129272531354745640408341441 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (8822915096383348584362459385949171681034297823596187129272531354745640408341441 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082E0AtanP3 * (q11EdgeS001G033082E0AtanDown ^ 2)) = q11EdgeS001G033082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082E0AtanDown ^ 2) 3 q11EdgeS001G033082E0AtanP3 q11EdgeS001G033082E0AtanP4 q11EdgeS001G033082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d47a49339512be62 : q11EdgeS001G033082E0AtanP5 = N3.frac (480856094735716642654127049582788461513522510759527316590467510866783016145802812573403265938410801) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G033082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082E0AtanP5_exact : (q11EdgeS001G033082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G033082E0AtanP5 := by
  have hBridge1 : q11EdgeS001G033082E0AtanP5 = N3.frac (480856094735716642654127049582788461513522510759527316590467510866783016145802812573403265938410801) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_d47a49339512be62
  have hBridge2 : q11EdgeS001G033082E0AtanP4 = N3.frac (8822915096383348584362459385949171681034297823596187129272531354745640408341441) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_47bedbccc2d466b0
  have hBridge3 : q11EdgeS001G033082E0AtanDown = N3.frac (7382466969) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7382466969 : Int) * (7382466969 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (54500818548376046961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G033082E0AtanDown * q11EdgeS001G033082E0AtanDown) = N3.frac (54500818548376046961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082E0AtanDown ^ 2) = (q11EdgeS001G033082E0AtanDown * q11EdgeS001G033082E0AtanDown) := pow_two q11EdgeS001G033082E0AtanDown
  have hBridge10 : (q11EdgeS001G033082E0AtanDown ^ 2) = N3.frac (54500818548376046961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8822915096383348584362459385949171681034297823596187129272531354745640408341441 : Int) * (54500818548376046961 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (480856094735716642654127049582788461513522510759527316590467510866783016145802812573403265938410801 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082E0AtanP4 * (q11EdgeS001G033082E0AtanDown ^ 2)) = N3.frac (480856094735716642654127049582788461513522510759527316590467510866783016145802812573403265938410801) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (480856094735716642654127049582788461513522510759527316590467510866783016145802812573403265938410801 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (480856094735716642654127049582788461513522510759527316590467510866783016145802812573403265938410801 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082E0AtanP4 * (q11EdgeS001G033082E0AtanDown ^ 2)) = q11EdgeS001G033082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082E0AtanDown ^ 2) 4 q11EdgeS001G033082E0AtanP4 q11EdgeS001G033082E0AtanP5 q11EdgeS001G033082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5a59da92851e69ed : q11EdgeS001G033082E0AtanP6 = N3.frac (26207050767072015229140029794277360495920075726076401544322629885440089552481241628919147408313396896367951142885625761) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS001G033082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082E0AtanP6_exact : (q11EdgeS001G033082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G033082E0AtanP6 := by
  have hBridge1 : q11EdgeS001G033082E0AtanP6 = N3.frac (26207050767072015229140029794277360495920075726076401544322629885440089552481241628919147408313396896367951142885625761) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_5a59da92851e69ed
  have hBridge2 : q11EdgeS001G033082E0AtanP5 = N3.frac (480856094735716642654127049582788461513522510759527316590467510866783016145802812573403265938410801) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_d47a49339512be62
  have hBridge3 : q11EdgeS001G033082E0AtanDown = N3.frac (7382466969) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7382466969 : Int) * (7382466969 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (54500818548376046961 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G033082E0AtanDown * q11EdgeS001G033082E0AtanDown) = N3.frac (54500818548376046961) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082E0AtanDown ^ 2) = (q11EdgeS001G033082E0AtanDown * q11EdgeS001G033082E0AtanDown) := pow_two q11EdgeS001G033082E0AtanDown
  have hBridge10 : (q11EdgeS001G033082E0AtanDown ^ 2) = N3.frac (54500818548376046961) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (480856094735716642654127049582788461513522510759527316590467510866783016145802812573403265938410801 : Int) * (54500818548376046961 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (26207050767072015229140029794277360495920075726076401544322629885440089552481241628919147408313396896367951142885625761 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082E0AtanP5 * (q11EdgeS001G033082E0AtanDown ^ 2)) = N3.frac (26207050767072015229140029794277360495920075726076401544322629885440089552481241628919147408313396896367951142885625761) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26207050767072015229140029794277360495920075726076401544322629885440089552481241628919147408313396896367951142885625761 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (26207050767072015229140029794277360495920075726076401544322629885440089552481241628919147408313396896367951142885625761 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082E0AtanP5 * (q11EdgeS001G033082E0AtanDown ^ 2)) = q11EdgeS001G033082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082E0AtanDown ^ 2) 5 q11EdgeS001G033082E0AtanP5 q11EdgeS001G033082E0AtanP6 q11EdgeS001G033082E0AtanP5_exact hBridge19
def q11EdgeS001G033082E0AtanSeries : QI := ⟨((1676897463474840896033009413610964897072160717658797587516564409539661574645580465753041702161720130110063453469247076765430997947133243675974414919 : Rat) / (5005 * 2 ^ 481)), ((1676897463503261574812443069884964201790283418544038788223336719669186337195631230191923903335993301921076252545262692521782859865614742365519367609 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS001G033082E0AtanShifted : QI := ⟨((1676897463474840896033009413610964897072160717658797587516564409539661574645580465753041702161720130110063453469247076765430997947133243675974414919 : Rat) / (5005 * 2 ^ 481)), ((1676897463503261574812443069884964201790283418544038788223336719669186337195631230191923903335993301921076252545262692521782859865614742365519367609 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS001G033082E0AtanPositive : QI := ⟨((904244430698269195834098317931377708763305786297151775640496523345827502734700459438610127036084960242152872214535514670774006446050246189823103146778169456046571 : Rat) / (95462799072265625 * 2 ^ 481)), ((904244430698811277265213986632879835760276375786828998356055331618568945770790386544859594059976455777012226606288585290603207187267056419419472391787560834059797 : Rat) / (95462799072265625 * 2 ^ 481))⟩
def q11EdgeS001G033082E0AtanValue : QI := ⟨((208513224123 : Rat) / 137438953472), ((834052896493 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_847439a36fe4ffb8 : q11EdgeS001G033082E0AtanSeries.lo = N3.frac (1676897463474840896033009413610964897072160717658797587516564409539661574645580465753041702161720130110063453469247076765430997947133243675974414919) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G033082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e8e285858473aea8 : q11EdgeS001G033082E0AtanSeries.hi = N3.frac (1676897463503261574812443069884964201790283418544038788223336719669186337195631230191923903335993301921076252545262692521782859865614742365519367609) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G033082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082E0AtanSeries_exact : atser q11EdgeS001G033082E0AtanRatio = q11EdgeS001G033082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G033082E0AtanRatio q11EdgeS001G033082E0AtanDown q11EdgeS001G033082E0AtanUp q11EdgeS001G033082E0AtanH0 q11EdgeS001G033082E0AtanP6 q11EdgeS001G033082E0AtanSeries
    q11EdgeS001G033082E0AtanDown_exact q11EdgeS001G033082E0AtanUp_exact q11EdgeS001G033082E0AtanH0_exact q11EdgeS001G033082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082E0AtanDown = N3.frac (7382466969) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G033082E0AtanUp = N3.frac (59059735753) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G033082E0AtanH0 = N3.frac (925000492262195591821571212160170901195302791967426126597574807665829663657344234439820994795921578713847725421133) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_c2b7a33bda377e37
  have hBridge7 : q11EdgeS001G033082E0AtanP6 = N3.frac (26207050767072015229140029794277360495920075726076401544322629885440089552481241628919147408313396896367951142885625761) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_5a59da92851e69ed
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (7382466969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7382466969 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G033082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (7382466969 : Int) * (925000492262195591821571212160170901195302791967426126597574807665829663657344234439820994795921578713847725421133 : Int) * (((385 * 2 ^ 407 : Nat) : Int) : Int) = (6828785580434399044040156015453752815469285479653001903554208373099515481930723545014570712353611950769314335817295987055877 : Int) * 137438953472 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G033082E0AtanDown * q11EdgeS001G033082E0AtanH0) = N3.frac (6828785580434399044040156015453752815469285479653001903554208373099515481930723545014570712353611950769314335817295987055877) (((385 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (7382466969 : Int) * (26207050767072015229140029794277360495920075726076401544322629885440089552481241628919147408313396896367951142885625761 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (193472686642815265273391236231928479085635418311737726371342404608473715149594758317603360913515608587623515382558931525477988409 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G033082E0AtanDown * q11EdgeS001G033082E0AtanP6) = N3.frac (193472686642815265273391236231928479085635418311737726371342404608473715149594758317603360913515608587623515382558931525477988409) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (193472686642815265273391236231928479085635418311737726371342404608473715149594758317603360913515608587623515382558931525477988409 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (193472686642815265273391236231928479085635418311737726371342404608473715149594758317603360913515608587623515382558931525477988409 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G033082E0AtanDown * q11EdgeS001G033082E0AtanP6) / (13 : Rat)) = N3.frac (193472686642815265273391236231928479085635418311737726371342404608473715149594758317603360913515608587623515382558931525477988409) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((6828785580434399044040156015453752815469285479653001903554208373099515481930723545014570712353611950769314335817295987055877 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (193472686642815265273391236231928479085635418311737726371342404608473715149594758317603360913515608587623515382558931525477988409 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (1676897463474840896033009413610964897072160717658797587516564409539661574645580465753041702161720130110063453469247076765430997947133243675974414919 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G033082E0AtanDown * q11EdgeS001G033082E0AtanH0) - ((q11EdgeS001G033082E0AtanDown * q11EdgeS001G033082E0AtanP6) / (13 : Rat))) = N3.frac (1676897463474840896033009413610964897072160717658797587516564409539661574645580465753041702161720130110063453469247076765430997947133243675974414919) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((6828785580434399044040156015453752815469285479653001903554208373099515481930723545014570712353611950769314335817295987055877 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (193472686642815265273391236231928479085635418311737726371342404608473715149594758317603360913515608587623515382558931525477988409 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (1676897463474841045006978128578719157583412616243726483455836509577710880579232014277802367349684034664651356876265689235537842517510518294025489849 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G033082E0AtanDown * q11EdgeS001G033082E0AtanH0) + ((q11EdgeS001G033082E0AtanDown * q11EdgeS001G033082E0AtanP6) / (13 : Rat))) = N3.frac (1676897463474841045006978128578719157583412616243726483455836509577710880579232014277802367349684034664651356876265689235537842517510518294025489849) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((59059735753 : Int) * 137438953472 - (7382466969 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS001G033082E0AtanUp - q11EdgeS001G033082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1676897463474841045006978128578719157583412616243726483455836509577710880579232014277802367349684034664651356876265689235537842517510518294025489849 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 481 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (1676897463503261574812443069884964201790283418544038788223336719669186337195631230191923903335993301921076252545262692521782859865614742365519367609 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G033082E0AtanDown * q11EdgeS001G033082E0AtanH0) + ((q11EdgeS001G033082E0AtanDown * q11EdgeS001G033082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G033082E0AtanUp - q11EdgeS001G033082E0AtanDown)) = N3.frac (1676897463503261574812443069884964201790283418544038788223336719669186337195631230191923903335993301921076252545262692521782859865614742365519367609) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G033082E0AtanSeries.lo = N3.frac (1676897463474840896033009413610964897072160717658797587516564409539661574645580465753041702161720130110063453469247076765430997947133243675974414919) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_847439a36fe4ffb8
  have hBridge52 : q11EdgeS001G033082E0AtanSeries.hi = N3.frac (1676897463503261574812443069884964201790283418544038788223336719669186337195631230191923903335993301921076252545262692521782859865614742365519367609) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e8e285858473aea8
  have hInt53 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1676897463474840896033009413610964897072160717658797587516564409539661574645580465753041702161720130110063453469247076765430997947133243675974414919 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (1676897463474840896033009413610964897072160717658797587516564409539661574645580465753041702161720130110063453469247076765430997947133243675974414919 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G033082E0AtanDown * q11EdgeS001G033082E0AtanH0) - ((q11EdgeS001G033082E0AtanDown * q11EdgeS001G033082E0AtanP6) / (13 : Rat))) = q11EdgeS001G033082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1676897463503261574812443069884964201790283418544038788223336719669186337195631230191923903335993301921076252545262692521782859865614742365519367609 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (1676897463503261574812443069884964201790283418544038788223336719669186337195631230191923903335993301921076252545262692521782859865614742365519367609 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G033082E0AtanDown * q11EdgeS001G033082E0AtanH0) + ((q11EdgeS001G033082E0AtanDown * q11EdgeS001G033082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G033082E0AtanUp - q11EdgeS001G033082E0AtanDown)) = q11EdgeS001G033082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f11e1efb9b4d0a94 : q11EdgeS001G033082E0AtanShifted.lo = N3.frac (1676897463474840896033009413610964897072160717658797587516564409539661574645580465753041702161720130110063453469247076765430997947133243675974414919) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G033082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7608090ff5d7f7ab : q11EdgeS001G033082E0AtanShifted.hi = N3.frac (1676897463503261574812443069884964201790283418544038788223336719669186337195631230191923903335993301921076252545262692521782859865614742365519367609) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G033082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082E0AtanShifted_exact : atanS q11EdgeS001G033082E0AtanReduced = q11EdgeS001G033082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G033082E0AtanReduced q11EdgeS001G033082E0AtanRatio q11EdgeS001G033082E0AtanIndex q11EdgeS001G033082E0AtanSeries q11EdgeS001G033082E0AtanShifted
    q11EdgeS001G033082E0AtanIndex_exact q11EdgeS001G033082E0AtanRatio_exact q11EdgeS001G033082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082E0AtanSeries.lo = N3.frac (1676897463474840896033009413610964897072160717658797587516564409539661574645580465753041702161720130110063453469247076765430997947133243675974414919) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_847439a36fe4ffb8
  have hBridge5 : q11EdgeS001G033082E0AtanSeries.hi = N3.frac (1676897463503261574812443069884964201790283418544038788223336719669186337195631230191923903335993301921076252545262692521782859865614742365519367609) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e8e285858473aea8
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (1676897463474840896033009413610964897072160717658797587516564409539661574645580465753041702161720130110063453469247076765430997947133243675974414919 : Int) * 1) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (1676897463474840896033009413610964897072160717658797587516564409539661574645580465753041702161720130110063453469247076765430997947133243675974414919 : Int) * 1 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G033082E0AtanSeries.lo) = N3.frac (1676897463474840896033009413610964897072160717658797587516564409539661574645580465753041702161720130110063453469247076765430997947133243675974414919) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (1676897463503261574812443069884964201790283418544038788223336719669186337195631230191923903335993301921076252545262692521782859865614742365519367609 : Int) * 1) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (1676897463503261574812443069884964201790283418544038788223336719669186337195631230191923903335993301921076252545262692521782859865614742365519367609 : Int) * 1 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G033082E0AtanSeries.hi) = N3.frac (1676897463503261574812443069884964201790283418544038788223336719669186337195631230191923903335993301921076252545262692521782859865614742365519367609) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G033082E0AtanShifted.lo = N3.frac (1676897463474840896033009413610964897072160717658797587516564409539661574645580465753041702161720130110063453469247076765430997947133243675974414919) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f11e1efb9b4d0a94
  have hBridge17 : q11EdgeS001G033082E0AtanShifted.hi = N3.frac (1676897463503261574812443069884964201790283418544038788223336719669186337195631230191923903335993301921076252545262692521782859865614742365519367609) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7608090ff5d7f7ab
  have hInt18 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1676897463474840896033009413610964897072160717658797587516564409539661574645580465753041702161720130110063453469247076765430997947133243675974414919 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (1676897463474840896033009413610964897072160717658797587516564409539661574645580465753041702161720130110063453469247076765430997947133243675974414919 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G033082E0AtanSeries.lo) = q11EdgeS001G033082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1676897463503261574812443069884964201790283418544038788223336719669186337195631230191923903335993301921076252545262692521782859865614742365519367609 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (1676897463503261574812443069884964201790283418544038788223336719669186337195631230191923903335993301921076252545262692521782859865614742365519367609 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G033082E0AtanSeries.hi) = q11EdgeS001G033082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G033082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c208a3fad8193920 : q11EdgeS001G033082E0AtanPositive.lo = N3.frac (904244430698269195834098317931377708763305786297151775640496523345827502734700459438610127036084960242152872214535514670774006446050246189823103146778169456046571) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G033082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_592dc6699990bba7 : q11EdgeS001G033082E0AtanPositive.hi = N3.frac (904244430698811277265213986632879835760276375786828998356055331618568945770790386544859594059976455777012226606288585290603207187267056419419472391787560834059797) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G033082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082E0AtanPositive_exact : atanP q11EdgeS001G033082E0AtanMagnitude = q11EdgeS001G033082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G033082E0AtanMagnitude q11EdgeS001G033082E0AtanReduced q11EdgeS001G033082E0AtanShifted q11EdgeS001G033082E0AtanPositive
    q11EdgeS001G033082E0AtanReduced_exact q11EdgeS001G033082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082E0AtanMagnitude = N3.frac (12029608252774466888329) (646164594050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (646164594050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 646164594049999999999 rfl
  have hInt7 : (1 : Int) * 646164594050000000000 < (12029608252774466888329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11383443658724466888328 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G033082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G033082E0AtanShifted.lo = N3.frac (1676897463474840896033009413610964897072160717658797587516564409539661574645580465753041702161720130110063453469247076765430997947133243675974414919) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f11e1efb9b4d0a94
  have hBridge24 : q11EdgeS001G033082E0AtanShifted.hi = N3.frac (1676897463503261574812443069884964201790283418544038788223336719669186337195631230191923903335993301921076252545262692521782859865614742365519367609) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7608090ff5d7f7ab
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) - (1676897463503261574812443069884964201790283418544038788223336719669186337195631230191923903335993301921076252545262692521782859865614742365519367609 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (904244430698269195834098317931377708763305786297151775640496523345827502734700459438610127036084960242152872214535514670774006446050246189823103146778169456046571 : Int) * 100000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G033082E0AtanShifted.hi) = N3.frac (904244430698269195834098317931377708763305786297151775640496523345827502734700459438610127036084960242152872214535514670774006446050246189823103146778169456046571) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) - (1676897463474840896033009413610964897072160717658797587516564409539661574645580465753041702161720130110063453469247076765430997947133243675974414919 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (904244430698811277265213986632879835760276375786828998356055331618568945770790386544859594059976455777012226606288585290603207187267056419419472391787560834059797 : Int) * 200000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G033082E0AtanShifted.lo) = N3.frac (904244430698811277265213986632879835760276375786828998356055331618568945770790386544859594059976455777012226606288585290603207187267056419419472391787560834059797) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G033082E0AtanPositive.lo = N3.frac (904244430698269195834098317931377708763305786297151775640496523345827502734700459438610127036084960242152872214535514670774006446050246189823103146778169456046571) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c208a3fad8193920
  have hBridge46 : q11EdgeS001G033082E0AtanPositive.hi = N3.frac (904244430698811277265213986632879835760276375786828998356055331618568945770790386544859594059976455777012226606288585290603207187267056419419472391787560834059797) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_592dc6699990bba7
  have hInt47 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (904244430698269195834098317931377708763305786297151775640496523345827502734700459438610127036084960242152872214535514670774006446050246189823103146778169456046571 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (904244430698269195834098317931377708763305786297151775640496523345827502734700459438610127036084960242152872214535514670774006446050246189823103146778169456046571 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G033082E0AtanShifted.hi) = q11EdgeS001G033082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (904244430698811277265213986632879835760276375786828998356055331618568945770790386544859594059976455777012226606288585290603207187267056419419472391787560834059797 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (904244430698811277265213986632879835760276375786828998356055331618568945770790386544859594059976455777012226606288585290603207187267056419419472391787560834059797 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G033082E0AtanShifted.lo) = q11EdgeS001G033082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G033082E0AtanValue_exact : atanI q11EdgeS001G033082E0AtanArgument = q11EdgeS001G033082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G033082E0AtanArgument q11EdgeS001G033082E0AtanMagnitude q11EdgeS001G033082E0AtanPositive q11EdgeS001G033082E0AtanValue
    q11EdgeS001G033082E0AtanMagnitude_exact q11EdgeS001G033082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082E0AtanArgument = N3.frac (12029608252774466888329) (646164594050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (646164594050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 646164594049999999999 rfl
  have hInt7 : (0 : Int) * 646164594050000000000 ≤ (12029608252774466888329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12029608252774466888329 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G033082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G033082E0AtanPositive.lo = N3.frac (904244430698269195834098317931377708763305786297151775640496523345827502734700459438610127036084960242152872214535514670774006446050246189823103146778169456046571) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c208a3fad8193920
  have hBridge10 : q11EdgeS001G033082E0AtanPositive.hi = N3.frac (904244430698811277265213986632879835760276375786828998356055331618568945770790386544859594059976455777012226606288585290603207187267056419419472391787560834059797) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_592dc6699990bba7
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1668105792984 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) ≤ (904244430698269195834098317931377708763305786297151775640496523345827502734700459438610127036084960242152872214535514670774006446050246189823103146778169456046571 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 480517084033688703614543039003003790504530986626153405934310034988622783352454336539095303917585690316840388900269909330898758476200661154336148599329765873156096 rfl
  have hInt13 : (904244430698269195834098317931377708763305786297151775640496523345827502734700459438610127036084960242152872214535514670774006446050246189823103146778169456046571 : Int) * 1099511627776 < ((1668105792984 : Int)+1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 115504625192215422288201030482271377352514519051572600003269332951325701174863737828509220535874137703443645457283196885215938723614626167059051400670234126843903 rfl
  have hBridge14 : (rdn q11EdgeS001G033082E0AtanPositive.lo) = N3.frac (1668105792984) 1099511627776 := root129_rdn_cert (1668105792984 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1668105792986 : Int)-1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) < (904244430698811277265213986632879835760276375786828998356055331618568945770790386544859594059976455777012226606288585290603207187267056419419472391787560834059797 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 480520211520917087439138880283136093240765777763375725413369669635089565734673051942863317000370360793429421997402573187144811754377613872761027045711621990121471 rfl
  have hInt17 : (904244430698811277265213986632879835760276375786828998356055331618568945770790386544859594059976455777012226606288585290603207187267056419419472391787560834059797 : Int) * 1099511627776 ≤ (1668105792986 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 115501497704987038463605189202139074616279727914350280524209698304858918792645022424741207453089467226854612360150533028969885445437673448634172954288378009878528 rfl
  have hBridge18 : (rup q11EdgeS001G033082E0AtanPositive.hi) = N3.frac (1668105792986) 1099511627776 := root129_rup_cert (1668105792986 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G033082E0AtanValue.lo = N3.frac (208513224123) (137438953472) := rfl
  have hBridge20 : q11EdgeS001G033082E0AtanValue.hi = N3.frac (834052896493) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1668105792984 : Int) * 137438953472 = (208513224123 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G033082E0AtanPositive.lo) = q11EdgeS001G033082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1668105792986 : Int) * 549755813888 = (834052896493 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G033082E0AtanPositive.hi) = q11EdgeS001G033082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G033082E0 : EV := ⟨⟨((-55789760807 : Rat) / 549755813888), ((-111579521321 : Rat) / 1099511627776)⟩, ⟨((1926770786377 : Rat) / 2199023255552), ((481692696655 : Rat) / 549755813888)⟩, ⟨((208513224123 : Rat) / 137438953472), ((834052896493 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G033082E0AtU_exact : edge q11EdgeS001G033082E0U q11EdgeS001G033082Y = q11EdgeS001G033082E0 := by
  refine q11Edge082_exact q11EdgeS001G033082E0U q11EdgeS001G033082Y q11EdgeS001G033082E0LogArgument q11EdgeS001G033082E0AtanArgument q11EdgeS001G033082E0LogValue q11EdgeS001G033082E0AtanValue q11EdgeS001G033082E0
    q11EdgeS001G033082E0LogArgument_exact q11EdgeS001G033082E0AtanArgument_exact q11EdgeS001G033082E0LogValue_exact q11EdgeS001G033082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082E0U = N3.frac (12029608252774466888329) (5015923749837104605000) := rfl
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
  have hInt18 : (0 : Int) * 5015923749837104605000 ≤ (12029608252774466888329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12029608252774466888329 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G033082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003184749967420921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003184749967420920 rfl
  have hInt22 : (0 : Int) * 1003184749967420921 ≤ (129232918810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129232918810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G033082E0LogValue.lo = N3.frac (1926770786377) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G033082E0LogValue.hi = N3.frac (481692696655) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1926770786377 : Int) * (2199023255552 : Int) = (1926770786377 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082E0LogValue.lo) = N3.frac (1926770786377) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (481692696655 : Int) * (549755813888 : Int) = (481692696655 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082E0LogValue.hi) = N3.frac (481692696655) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G033082E0AtanValue.lo = N3.frac (208513224123) (137438953472) := rfl
  have hBridge37 : q11EdgeS001G033082E0AtanValue.hi = N3.frac (834052896493) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1926770786377 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-272252469175 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082E0LogValue.lo) - (1 : Rat)) = N3.frac (-272252469175) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (441205318958695415926906840678400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12029608252774466888329 : Int) * (-272252469175 : Int) * (441205318958695415926906840678400 : Int) = (-131003622001032246189673969590343 : Int) * 5015923749837104605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G033082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082E0LogValue.lo) - (1 : Rat))) = N3.frac (-131003622001032246189673969590343) (441205318958695415926906840678400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003184749967420921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1077161423239002480290299904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (129232918810000000 : Int) * (208513224123 : Int) * (1077161423239002480290299904 : Int) = (210521660655460878543984375 : Int) * 1003184749967420921 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS001G033082Y * q11EdgeS001G033082E0AtanValue.lo) = N3.frac (210521660655460878543984375) (1077161423239002480290299904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (441205318958695415926906840678400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1077161423239002480290299904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (441205318958695415926906840678400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-131003622001032246189673969590343 : Int) * 1077161423239002480290299904 + (210521660655460878543984375 : Int) * 441205318958695415926906840678400) * (441205318958695415926906840678400 : Int) = (-44773949796555470338057969590343 : Int) * 441205318958695415926906840678400 * 1077161423239002480290299904 := rfl
  have hBridge57 : ((q11EdgeS001G033082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082E0AtanValue.lo)) = N3.frac (-44773949796555470338057969590343) (441205318958695415926906840678400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((481692696655 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-68063117233 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082E0LogValue.hi) - (1 : Rat)) = N3.frac (-68063117233) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2757533243491846349543167754240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12029608252774466888329 : Int) * (-68063117233 : Int) * (2757533243491846349543167754240000 : Int) = (-818772636775652837329413446473657 : Int) * 5015923749837104605000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G033082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082E0LogValue.hi) - (1 : Rat))) = N3.frac (-818772636775652837329413446473657) (2757533243491846349543167754240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003184749967420921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4308645692956009921161199616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (129232918810000000 : Int) * (834052896493 : Int) * (4308645692956009921161199616 : Int) = (842086642622853146354140625 : Int) * 1003184749967420921 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G033082Y * q11EdgeS001G033082E0AtanValue.hi) = N3.frac (842086642622853146354140625) (4308645692956009921161199616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2757533243491846349543167754240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4308645692956009921161199616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2757533243491846349543167754240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-818772636775652837329413446473657 : Int) * 4308645692956009921161199616 + (842086642622853146354140625 : Int) * 2757533243491846349543167754240000) * (2757533243491846349543167754240000 : Int) = (-279837185497026823662763446473657 : Int) * 2757533243491846349543167754240000 * 4308645692956009921161199616 := rfl
  have hBridge77 : ((q11EdgeS001G033082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082E0AtanValue.hi)) = N3.frac (-279837185497026823662763446473657) (2757533243491846349543167754240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (441205318958695415926906840678400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-111579521614 : Int) * 441205318958695415926906840678400 ≤ (-44773949796555470338057969590343 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 191909905383618526712447402770432 rfl
  have hInt80 : (-44773949796555470338057969590343 : Int) * 1099511627776 < ((-111579521614 : Int)+1) * 441205318958695415926906840678400 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 249295413575076889214459437907967 rfl
  have hBridge81 : (rdn ((q11EdgeS001G033082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082E0AtanValue.lo))) = N3.frac (-111579521614) 1099511627776 := root129_rdn_cert (-111579521614 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2757533243491846349543167754240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-111579521321 : Int)-1) * 2757533243491846349543167754240000 < (-279837185497026823662763446473657 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 231864998219799882962480731783167 rfl
  have hInt84 : (-279837185497026823662763446473657 : Int) * 1099511627776 ≤ (-111579521321 : Int) * 2757533243491846349543167754240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2525668245272046466580687022456832 rfl
  have hBridge85 : (rup ((q11EdgeS001G033082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082E0AtanValue.hi))) = N3.frac (-111579521321) 1099511627776 := root129_rup_cert (-111579521321 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G033082E0.g.lo = N3.frac (-55789760807) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-111579521614 : Int) * 549755813888 = (-55789760807 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G033082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082E0AtanValue.lo))) = q11EdgeS001G033082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G033082E0.g.hi = N3.frac (-111579521321) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-111579521321 : Int) * 1099511627776 = (-111579521321 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G033082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082E0AtanValue.hi))) = q11EdgeS001G033082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G033082E0.l.lo = N3.frac (1926770786377) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1926770786377 : Int) * 2199023255552 = (1926770786377 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082E0LogValue.lo) = q11EdgeS001G033082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G033082E0.l.hi = N3.frac (481692696655) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (481692696655 : Int) * 549755813888 = (481692696655 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082E0LogValue.hi) = q11EdgeS001G033082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G033082E0.a.lo = N3.frac (208513224123) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (208513224123 : Int) * 137438953472 = (208513224123 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS001G033082E0AtanValue.lo = q11EdgeS001G033082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G033082E0.a.hi = N3.frac (834052896493) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (834052896493 : Int) * 549755813888 = (834052896493 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G033082E0AtanValue.hi = q11EdgeS001G033082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G033082E0_exact : edge (q11EdgeS001G033082X) q11EdgeS001G033082Y = q11EdgeS001G033082E0 := by
  rw [q11EdgeS001G033082E0U_exact]
  exact q11EdgeS001G033082E0AtU_exact

end Li2Lean.P0.Q11Data
end
