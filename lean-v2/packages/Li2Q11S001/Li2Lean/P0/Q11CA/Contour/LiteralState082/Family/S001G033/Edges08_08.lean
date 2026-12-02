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
def q11EdgeS001G033082P08U : Rat := ((5759703565478086132079 : Rat) / 5015923749837104605000)
def q11EdgeS001G033082P08LogArgument : Rat := ((33591713844784779319256020672956259032862241 : Rat) / 25159491064179920738934272409712206025000000)
def q11EdgeS001G033082P08AtanArgument : Rat := ((5759703565478086132079 : Rat) / 646164594050000000000)
theorem q11EdgeS001G033082P08U_exact : q11EdgeS001G033082X - pinnedEdge 8 = q11EdgeS001G033082P08U := by
  have hBridge1 : q11EdgeS001G033082X = N3.frac (12029608252774466888329) (5015923749837104605000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029608252774466888329 : Int) * 32 - (40 : Int) * 5015923749837104605000) * (5015923749837104605000 : Int) = (5759703565478086132079 : Int) * 5015923749837104605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G033082X - pinnedEdge 8) = N3.frac (5759703565478086132079) (5015923749837104605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G033082P08U = N3.frac (5759703565478086132079) (5015923749837104605000) := rfl
  have hInt9 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5759703565478086132079 : Int) * 5015923749837104605000 = (5759703565478086132079 : Int) * 5015923749837104605000 := rfl
  have hBridge12 : (q11EdgeS001G033082X - pinnedEdge 8) = q11EdgeS001G033082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G033082P08LogArgument_exact : q11EdgeS001G033082P08U ^ 2 + q11EdgeS001G033082Y ^ 2 = q11EdgeS001G033082P08LogArgument := by
  have hBridge1 : q11EdgeS001G033082P08U = N3.frac (5759703565478086132079) (5015923749837104605000) := rfl
  have hInt2 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5759703565478086132079 : Int) * (5759703565478086132079 : Int) * (25159491064179920738934272409712206025000000 : Int) = (33174185162180978023853520672956259032862241 : Int) * 5015923749837104605000 * 5015923749837104605000 := rfl
  have hBridge6 : (q11EdgeS001G033082P08U * q11EdgeS001G033082P08U) = N3.frac (33174185162180978023853520672956259032862241) (25159491064179920738934272409712206025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P08U ^ 2) = (q11EdgeS001G033082P08U * q11EdgeS001G033082P08U) := pow_two q11EdgeS001G033082P08U
  have hBridge8 : (q11EdgeS001G033082P08U ^ 2) = N3.frac (33174185162180978023853520672956259032862241) (25159491064179920738934272409712206025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((33174185162180978023853520672956259032862241 : Int) * 1006379642567196829557370896388488241 + (16701147304152051816100000000000000 : Int) * 25159491064179920738934272409712206025000000) * (25159491064179920738934272409712206025000000 : Int) = (33591713844784779319256020672956259032862241 : Int) * 25159491064179920738934272409712206025000000 * 1006379642567196829557370896388488241 := rfl
  have hBridge21 : ((q11EdgeS001G033082P08U ^ 2) + (q11EdgeS001G033082Y ^ 2)) = N3.frac (33591713844784779319256020672956259032862241) (25159491064179920738934272409712206025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G033082P08LogArgument = N3.frac (33591713844784779319256020672956259032862241) (25159491064179920738934272409712206025000000) := rfl
  have hInt23 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33591713844784779319256020672956259032862241 : Int) * 25159491064179920738934272409712206025000000 = (33591713844784779319256020672956259032862241 : Int) * 25159491064179920738934272409712206025000000 := rfl
  have hBridge26 : ((q11EdgeS001G033082P08U ^ 2) + (q11EdgeS001G033082Y ^ 2)) = q11EdgeS001G033082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G033082P08AtanArgument_exact : q11EdgeS001G033082P08U / q11EdgeS001G033082Y = q11EdgeS001G033082P08AtanArgument := by
  have hBridge1 : q11EdgeS001G033082P08U = N3.frac (5759703565478086132079) (5015923749837104605000) := rfl
  have hBridge2 : q11EdgeS001G033082Y = N3.frac (129232918810000000) (1003184749967420921) := rfl
  have hInt3 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003184749967420921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (129232918810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5759703565478086132079 : Int) * 1003184749967420921 * (646164594050000000000 : Int) = (5759703565478086132079 : Int) * 5015923749837104605000 * (129232918810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G033082P08U / q11EdgeS001G033082Y) = N3.frac (5759703565478086132079) (646164594050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G033082P08AtanArgument = N3.frac (5759703565478086132079) (646164594050000000000) := rfl
  have hInt10 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5759703565478086132079 : Int) * 646164594050000000000 = (5759703565478086132079 : Int) * 646164594050000000000 := rfl
  have hBridge13 : (q11EdgeS001G033082P08U / q11EdgeS001G033082Y) = q11EdgeS001G033082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G033082P08LogK : Int := 1
def q11EdgeS001G033082P08LogDown : Rat := ((734006897735 : Rat) / 1099511627776)
def q11EdgeS001G033082P08LogUp : Rat := ((91750862217 : Rat) / 137438953472)
def q11EdgeS001G033082P08LogY : Rat := ((-365504730041 : Rat) / 1833518525511)
theorem q11EdgeS001G033082P08LogK_exact : logRed q11EdgeS001G033082P08LogArgument = q11EdgeS001G033082P08LogK := by
  have hBridge1 : q11EdgeS001G033082P08LogArgument = N3.frac (33591713844784779319256020672956259032862241) (25159491064179920738934272409712206025000000) := rfl
  have hInt2 : (25159491064179920738934272409712206025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-7882146864907255127551993014181881694108639 : Int) * 33591713844784779319256020672956259032862241 + (10523854448927915167078370203594329775984695 : Int) * 25159491064179920738934272409712206025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G033082P08LogArgument.num = (33591713844784779319256020672956259032862241 : Int) ∧ q11EdgeS001G033082P08LogArgument.den = (25159491064179920738934272409712206025000000 : Nat) := N3.canonical hInt2 (-7882146864907255127551993014181881694108639) (10523854448927915167078370203594329775984695) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 33591713844784779319256020672956259032862241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (33591713844784779319256020672956259032862241 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 33591713844784779319256020672956259032862241 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25159491064179920738934272409712206025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25159491064179920738934272409712206025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25159491064179920738934272409712206025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33591713844784779319256020672956259032862241 : Int) * 1 * (25159491064179920738934272409712206025000000 : Int) = (33591713844784779319256020672956259032862241 : Int) * 25159491064179920738934272409712206025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G033082P08LogArgument / pow2z (0 : Int)) = N3.frac (33591713844784779319256020672956259032862241) (25159491064179920738934272409712206025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25159491064179920738934272409712206025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25159491064179920738934272409712206024999999 rfl
  have hInt41 : (4 : Int) * 25159491064179920738934272409712206025000000 < (33591713844784779319256020672956259032862241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137177277634655002030972380019952998586722 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G033082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G033082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G033082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 33591713844784779319256020672956259032862241 : Int) - (Nat.log2 25159491064179920738934272409712206025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G033082P08LogArgument (0) he hBridge42
theorem q11EdgeS001G033082P08LogDown_exact : rdn (q11EdgeS001G033082P08LogArgument / pow2z q11EdgeS001G033082P08LogK) = q11EdgeS001G033082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G033082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G033082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G033082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P08LogArgument = N3.frac (33591713844784779319256020672956259032862241) (25159491064179920738934272409712206025000000) := rfl
  have hInt10 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50318982128359841477868544819424412050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33591713844784779319256020672956259032862241 : Int) * 1 * (50318982128359841477868544819424412050000000 : Int) = (33591713844784779319256020672956259032862241 : Int) * 25159491064179920738934272409712206025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P08LogArgument / pow2z q11EdgeS001G033082P08LogK) = N3.frac (33591713844784779319256020672956259032862241) (50318982128359841477868544819424412050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50318982128359841477868544819424412050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (734006897735 : Int) * 50318982128359841477868544819424412050000000 ≤ (33591713844784779319256020672956259032862241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44593310777460228365924854123014371527206016 rfl
  have hInt18 : (33591713844784779319256020672956259032862241 : Int) * 1099511627776 < ((734006897735 : Int)+1) * 50318982128359841477868544819424412050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5725671350899613111943690696410040522793983 rfl
  have hBridge19 : (rdn (q11EdgeS001G033082P08LogArgument / pow2z q11EdgeS001G033082P08LogK)) = N3.frac (734006897735) 1099511627776 := root129_rdn_cert (734006897735 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G033082P08LogDown = N3.frac (734006897735) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734006897735 : Int) * 1099511627776 = (734006897735 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G033082P08LogArgument / pow2z q11EdgeS001G033082P08LogK)) = q11EdgeS001G033082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G033082P08LogUp_exact : rup (q11EdgeS001G033082P08LogArgument / pow2z q11EdgeS001G033082P08LogK) = q11EdgeS001G033082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G033082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G033082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G033082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P08LogArgument = N3.frac (33591713844784779319256020672956259032862241) (25159491064179920738934272409712206025000000) := rfl
  have hInt10 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50318982128359841477868544819424412050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33591713844784779319256020672956259032862241 : Int) * 1 * (50318982128359841477868544819424412050000000 : Int) = (33591713844784779319256020672956259032862241 : Int) * 25159491064179920738934272409712206025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P08LogArgument / pow2z q11EdgeS001G033082P08LogK) = N3.frac (33591713844784779319256020672956259032862241) (50318982128359841477868544819424412050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50318982128359841477868544819424412050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((734006897736 : Int)-1) * 50318982128359841477868544819424412050000000 < (33591713844784779319256020672956259032862241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44593310777460228365924854123014371527206015 rfl
  have hInt18 : (33591713844784779319256020672956259032862241 : Int) * 1099511627776 ≤ (734006897736 : Int) * 50318982128359841477868544819424412050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5725671350899613111943690696410040522793984 rfl
  have hBridge19 : (rup (q11EdgeS001G033082P08LogArgument / pow2z q11EdgeS001G033082P08LogK)) = N3.frac (734006897736) 1099511627776 := root129_rup_cert (734006897736 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G033082P08LogUp = N3.frac (91750862217) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734006897736 : Int) * 137438953472 = (91750862217 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G033082P08LogArgument / pow2z q11EdgeS001G033082P08LogK)) = q11EdgeS001G033082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G033082P08LogY_exact : logCoordinate q11EdgeS001G033082P08LogDown = q11EdgeS001G033082P08LogY := by
  have hBridge1 : q11EdgeS001G033082P08LogDown = N3.frac (734006897735) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((734006897735 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-365504730041 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G033082P08LogDown - (1 : Rat)) = N3.frac (-365504730041) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((734006897735 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1833518525511 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G033082P08LogDown + (1 : Rat)) = N3.frac (1833518525511) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1833518525511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1833518525511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-365504730041 : Int) * 1099511627776 * (1833518525511 : Int) = (-365504730041 : Int) * 1099511627776 * (1833518525511 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G033082P08LogDown - (1 : Rat)) / (q11EdgeS001G033082P08LogDown + (1 : Rat))) = N3.frac (-365504730041) (1833518525511) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G033082P08LogDown = ((q11EdgeS001G033082P08LogDown - (1 : Rat)) / (q11EdgeS001G033082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G033082P08LogDown = N3.frac (-365504730041) (1833518525511) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G033082P08LogY = N3.frac (-365504730041) (1833518525511) := rfl
  have hInt23 : (1833518525511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1833518525511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-365504730041 : Int) * 1833518525511 = (-365504730041 : Int) * 1833518525511 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G033082P08LogDown = q11EdgeS001G033082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G033082P08LogH0 : Rat := ((1692516434037220780071262597626667853974330411464661451747062175560783363342989322905110925799559777483158933488749195310148 : Rat) / 1669854219673215713399464455178827170996611409649011009298331433131114949970380189893083970503314117175621950089806757865115)
def q11EdgeS001G033082P08LogH1 : Rat := ((169635342540912946367650222727487780141597130796551601894844046165436691140758878770142728834172793 : Rat) / 496715775994187753253696502444771149636866527963409493981215292027898791123614870311349873458722315)
def q11EdgeS001G033082P08LogH2 : Rat := ((30416232021787421753899375356796041428868763946032898405731732776552598048 : Rat) / 147753354283700035304088788638004419154726868277149262361204695997889595515)
def q11EdgeS001G033082P08LogH3 : Rat := ((1295811277437593039543651250891281828953180335869 : Rat) / 8790159184450800468748283426732300238582330992943)
def q11EdgeS001G033082P08LogH4 : Rat := ((42853013901743485664060 : Rat) / 373532242599114617534569)
def q11EdgeS001G033082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G033082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G033082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G033082P08LogP1 : Rat := ((133593707682344287861681 : Rat) / 3361790183392031557811121)
def q11EdgeS001G033082P08LogP2 : Rat := ((17847278732315655197027863260398584875388145761 : Rat) / 11301633237151029174104935834370100306748711276641)
def q11EdgeS001G033082P08LogP3 : Rat := ((2384284137890297768775618224940061212437569430757547208550950234484241 : Rat) / 37993719672951437649622831364058279211215480414124096035738350399457324561)
def q11EdgeS001G033082P08LogP4 : Rat := ((318525358148966700393220945360842382553724579746426280655495224749401465404410586881782269121 : Rat) / 127726913827076850836664814914369724192337107190591012738026789378602546288929538080061396032242881)
def q11EdgeS001G033082P08LogP5 : Rat := ((42552983585967078397132315862514127485305163927820669437715827867486813499650341796999576770985216174491889165452401 : Rat) / 429391085058826897731290859903126986827700076766888545248142368519429558563812048829650163843709344416588501451664594879601)
def q11EdgeS001G033082P08LogP6 : Rat := ((5684810850195280464389031009272215622817868286474934604818216167220807925651364876483007104239186192026792244769770339976496140759277346081 : Rat) / 1443522734586817098275218056355039090862126545933538307376970069881316142538405165504076704464009194720762236025045098079835222015382845432093842721)
theorem q11EdgeS001G033082P08LogH6_exact : hsum (q11EdgeS001G033082P08LogY ^ 2) 6 0 = q11EdgeS001G033082P08LogH6 := by
  have hBridge1 : q11EdgeS001G033082P08LogY = N3.frac (-365504730041) (1833518525511) := rfl
  have hInt2 : (1833518525511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833518525511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3361790183392031557811121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365504730041 : Int) * (-365504730041 : Int) * (3361790183392031557811121 : Int) = (133593707682344287861681 : Int) * 1833518525511 * 1833518525511 := rfl
  have hBridge6 : (q11EdgeS001G033082P08LogY * q11EdgeS001G033082P08LogY) = N3.frac (133593707682344287861681) (3361790183392031557811121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P08LogY ^ 2) = (q11EdgeS001G033082P08LogY * q11EdgeS001G033082P08LogY) := pow_two q11EdgeS001G033082P08LogY
  have hBridge8 : (q11EdgeS001G033082P08LogY ^ 2) = N3.frac (133593707682344287861681) (3361790183392031557811121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G033082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G033082P08LogH5_exact : hsum (q11EdgeS001G033082P08LogY ^ 2) 5 1 = q11EdgeS001G033082P08LogH5 := by
  have hBridge1 : q11EdgeS001G033082P08LogY = N3.frac (-365504730041) (1833518525511) := rfl
  have hInt2 : (1833518525511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833518525511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3361790183392031557811121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365504730041 : Int) * (-365504730041 : Int) * (3361790183392031557811121 : Int) = (133593707682344287861681 : Int) * 1833518525511 * 1833518525511 := rfl
  have hBridge6 : (q11EdgeS001G033082P08LogY * q11EdgeS001G033082P08LogY) = N3.frac (133593707682344287861681) (3361790183392031557811121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P08LogY ^ 2) = (q11EdgeS001G033082P08LogY * q11EdgeS001G033082P08LogY) := pow_two q11EdgeS001G033082P08LogY
  have hBridge8 : (q11EdgeS001G033082P08LogY ^ 2) = N3.frac (133593707682344287861681) (3361790183392031557811121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3361790183392031557811121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133593707682344287861681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3361790183392031557811121 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G033082P08LogY ^ 2) * q11EdgeS001G033082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G033082P08LogY ^ 2) * q11EdgeS001G033082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G033082P08LogY ^ 2) * q11EdgeS001G033082P08LogH6)) = q11EdgeS001G033082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082P08LogY ^ 2) 5 0 q11EdgeS001G033082P08LogH6 q11EdgeS001G033082P08LogH5 q11EdgeS001G033082P08LogH6_exact hBridge32
theorem q11EdgeS001G033082P08LogH4_exact : hsum (q11EdgeS001G033082P08LogY ^ 2) 4 2 = q11EdgeS001G033082P08LogH4 := by
  have hBridge1 : q11EdgeS001G033082P08LogY = N3.frac (-365504730041) (1833518525511) := rfl
  have hInt2 : (1833518525511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833518525511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3361790183392031557811121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365504730041 : Int) * (-365504730041 : Int) * (3361790183392031557811121 : Int) = (133593707682344287861681 : Int) * 1833518525511 * 1833518525511 := rfl
  have hBridge6 : (q11EdgeS001G033082P08LogY * q11EdgeS001G033082P08LogY) = N3.frac (133593707682344287861681) (3361790183392031557811121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P08LogY ^ 2) = (q11EdgeS001G033082P08LogY * q11EdgeS001G033082P08LogY) := pow_two q11EdgeS001G033082P08LogY
  have hBridge8 : (q11EdgeS001G033082P08LogY ^ 2) = N3.frac (133593707682344287861681) (3361790183392031557811121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P08LogH4 = N3.frac (42853013901743485664060) (373532242599114617534569) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3361790183392031557811121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3361790183392031557811121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133593707682344287861681 : Int) * (1 : Int) * (3361790183392031557811121 : Int) = (12144882516576753441971 : Int) * 3361790183392031557811121 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G033082P08LogY ^ 2) * q11EdgeS001G033082P08LogH5) = N3.frac (12144882516576753441971) (3361790183392031557811121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3361790183392031557811121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (373532242599114617534569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3361790183392031557811121 + (12144882516576753441971 : Int) * 9) * (373532242599114617534569 : Int) = (42853013901743485664060 : Int) * 9 * 3361790183392031557811121 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G033082P08LogY ^ 2) * q11EdgeS001G033082P08LogH5)) = N3.frac (42853013901743485664060) (373532242599114617534569) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (373532242599114617534569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (373532242599114617534569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42853013901743485664060 : Int) * 373532242599114617534569 = (42853013901743485664060 : Int) * 373532242599114617534569 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G033082P08LogY ^ 2) * q11EdgeS001G033082P08LogH5)) = q11EdgeS001G033082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082P08LogY ^ 2) 4 1 q11EdgeS001G033082P08LogH5 q11EdgeS001G033082P08LogH4 q11EdgeS001G033082P08LogH5_exact hBridge32
theorem q11EdgeS001G033082P08LogH3_exact : hsum (q11EdgeS001G033082P08LogY ^ 2) 3 3 = q11EdgeS001G033082P08LogH3 := by
  have hBridge1 : q11EdgeS001G033082P08LogY = N3.frac (-365504730041) (1833518525511) := rfl
  have hInt2 : (1833518525511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833518525511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3361790183392031557811121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365504730041 : Int) * (-365504730041 : Int) * (3361790183392031557811121 : Int) = (133593707682344287861681 : Int) * 1833518525511 * 1833518525511 := rfl
  have hBridge6 : (q11EdgeS001G033082P08LogY * q11EdgeS001G033082P08LogY) = N3.frac (133593707682344287861681) (3361790183392031557811121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P08LogY ^ 2) = (q11EdgeS001G033082P08LogY * q11EdgeS001G033082P08LogY) := pow_two q11EdgeS001G033082P08LogY
  have hBridge8 : (q11EdgeS001G033082P08LogY ^ 2) = N3.frac (133593707682344287861681) (3361790183392031557811121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P08LogH3 = N3.frac (1295811277437593039543651250891281828953180335869) (8790159184450800468748283426732300238582330992943) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082P08LogH4 = N3.frac (42853013901743485664060) (373532242599114617534569) := rfl
  have hInt19 : (3361790183392031557811121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (373532242599114617534569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1255737026350114352678326203818900034083190141849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133593707682344287861681 : Int) * (42853013901743485664060 : Int) * (1255737026350114352678326203818900034083190141849 : Int) = (5724893012496955266475006724625970695712884860 : Int) * 3361790183392031557811121 * 373532242599114617534569 := rfl
  have hBridge23 : ((q11EdgeS001G033082P08LogY ^ 2) * q11EdgeS001G033082P08LogH4) = N3.frac (5724893012496955266475006724625970695712884860) (1255737026350114352678326203818900034083190141849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1255737026350114352678326203818900034083190141849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8790159184450800468748283426732300238582330992943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1255737026350114352678326203818900034083190141849 + (5724893012496955266475006724625970695712884860 : Int) * 7) * (8790159184450800468748283426732300238582330992943 : Int) = (1295811277437593039543651250891281828953180335869 : Int) * 7 * 1255737026350114352678326203818900034083190141849 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G033082P08LogY ^ 2) * q11EdgeS001G033082P08LogH4)) = N3.frac (1295811277437593039543651250891281828953180335869) (8790159184450800468748283426732300238582330992943) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8790159184450800468748283426732300238582330992943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8790159184450800468748283426732300238582330992943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1295811277437593039543651250891281828953180335869 : Int) * 8790159184450800468748283426732300238582330992943 = (1295811277437593039543651250891281828953180335869 : Int) * 8790159184450800468748283426732300238582330992943 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G033082P08LogY ^ 2) * q11EdgeS001G033082P08LogH4)) = q11EdgeS001G033082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082P08LogY ^ 2) 3 2 q11EdgeS001G033082P08LogH4 q11EdgeS001G033082P08LogH3 q11EdgeS001G033082P08LogH4_exact hBridge32
theorem q11EdgeS001G033082P08LogH2_exact : hsum (q11EdgeS001G033082P08LogY ^ 2) 2 4 = q11EdgeS001G033082P08LogH2 := by
  have hBridge1 : q11EdgeS001G033082P08LogY = N3.frac (-365504730041) (1833518525511) := rfl
  have hInt2 : (1833518525511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833518525511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3361790183392031557811121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365504730041 : Int) * (-365504730041 : Int) * (3361790183392031557811121 : Int) = (133593707682344287861681 : Int) * 1833518525511 * 1833518525511 := rfl
  have hBridge6 : (q11EdgeS001G033082P08LogY * q11EdgeS001G033082P08LogY) = N3.frac (133593707682344287861681) (3361790183392031557811121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P08LogY ^ 2) = (q11EdgeS001G033082P08LogY * q11EdgeS001G033082P08LogY) := pow_two q11EdgeS001G033082P08LogY
  have hBridge8 : (q11EdgeS001G033082P08LogY ^ 2) = N3.frac (133593707682344287861681) (3361790183392031557811121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P08LogH2 = N3.frac (30416232021787421753899375356796041428868763946032898405731732776552598048) (147753354283700035304088788638004419154726868277149262361204695997889595515) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082P08LogH3 = N3.frac (1295811277437593039543651250891281828953180335869) (8790159184450800468748283426732300238582330992943) := rfl
  have hInt19 : (3361790183392031557811121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8790159184450800468748283426732300238582330992943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29550670856740007060817757727600883830945373655429852472240939199577919103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133593707682344287861681 : Int) * (1295811277437593039543651250891281828953180335869 : Int) * (29550670856740007060817757727600883830945373655429852472240939199577919103 : Int) = (173112233009482938616323525839031519584678058120609186698158715394935789 : Int) * 3361790183392031557811121 * 8790159184450800468748283426732300238582330992943 := rfl
  have hBridge23 : ((q11EdgeS001G033082P08LogY ^ 2) * q11EdgeS001G033082P08LogH3) = N3.frac (173112233009482938616323525839031519584678058120609186698158715394935789) (29550670856740007060817757727600883830945373655429852472240939199577919103) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29550670856740007060817757727600883830945373655429852472240939199577919103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (147753354283700035304088788638004419154726868277149262361204695997889595515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 29550670856740007060817757727600883830945373655429852472240939199577919103 + (173112233009482938616323525839031519584678058120609186698158715394935789 : Int) * 5) * (147753354283700035304088788638004419154726868277149262361204695997889595515 : Int) = (30416232021787421753899375356796041428868763946032898405731732776552598048 : Int) * 5 * 29550670856740007060817757727600883830945373655429852472240939199577919103 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G033082P08LogY ^ 2) * q11EdgeS001G033082P08LogH3)) = N3.frac (30416232021787421753899375356796041428868763946032898405731732776552598048) (147753354283700035304088788638004419154726868277149262361204695997889595515) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (147753354283700035304088788638004419154726868277149262361204695997889595515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (147753354283700035304088788638004419154726868277149262361204695997889595515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30416232021787421753899375356796041428868763946032898405731732776552598048 : Int) * 147753354283700035304088788638004419154726868277149262361204695997889595515 = (30416232021787421753899375356796041428868763946032898405731732776552598048 : Int) * 147753354283700035304088788638004419154726868277149262361204695997889595515 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G033082P08LogY ^ 2) * q11EdgeS001G033082P08LogH3)) = q11EdgeS001G033082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082P08LogY ^ 2) 2 3 q11EdgeS001G033082P08LogH3 q11EdgeS001G033082P08LogH2 q11EdgeS001G033082P08LogH3_exact hBridge32
theorem q11EdgeS001G033082P08LogH1_exact : hsum (q11EdgeS001G033082P08LogY ^ 2) 1 5 = q11EdgeS001G033082P08LogH1 := by
  have hBridge1 : q11EdgeS001G033082P08LogY = N3.frac (-365504730041) (1833518525511) := rfl
  have hInt2 : (1833518525511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833518525511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3361790183392031557811121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365504730041 : Int) * (-365504730041 : Int) * (3361790183392031557811121 : Int) = (133593707682344287861681 : Int) * 1833518525511 * 1833518525511 := rfl
  have hBridge6 : (q11EdgeS001G033082P08LogY * q11EdgeS001G033082P08LogY) = N3.frac (133593707682344287861681) (3361790183392031557811121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P08LogY ^ 2) = (q11EdgeS001G033082P08LogY * q11EdgeS001G033082P08LogY) := pow_two q11EdgeS001G033082P08LogY
  have hBridge8 : (q11EdgeS001G033082P08LogY ^ 2) = N3.frac (133593707682344287861681) (3361790183392031557811121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P08LogH1 = N3.frac (169635342540912946367650222727487780141597130796551601894844046165436691140758878770142728834172793) (496715775994187753253696502444771149636866527963409493981215292027898791123614870311349873458722315) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082P08LogH2 = N3.frac (30416232021787421753899375356796041428868763946032898405731732776552598048) (147753354283700035304088788638004419154726868277149262361204695997889595515) := rfl
  have hInt19 : (3361790183392031557811121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (147753354283700035304088788638004419154726868277149262361204695997889595515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (496715775994187753253696502444771149636866527963409493981215292027898791123614870311349873458722315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133593707682344287861681 : Int) * (30416232021787421753899375356796041428868763946032898405731732776552598048 : Int) * (496715775994187753253696502444771149636866527963409493981215292027898791123614870311349873458722315 : Int) = (4063417209517028616418055245897396929308288142081770567772282156137094099553921999692771014598688 : Int) * 3361790183392031557811121 * 147753354283700035304088788638004419154726868277149262361204695997889595515 := rfl
  have hBridge23 : ((q11EdgeS001G033082P08LogY ^ 2) * q11EdgeS001G033082P08LogH2) = N3.frac (4063417209517028616418055245897396929308288142081770567772282156137094099553921999692771014598688) (496715775994187753253696502444771149636866527963409493981215292027898791123614870311349873458722315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (496715775994187753253696502444771149636866527963409493981215292027898791123614870311349873458722315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (496715775994187753253696502444771149636866527963409493981215292027898791123614870311349873458722315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 496715775994187753253696502444771149636866527963409493981215292027898791123614870311349873458722315 + (4063417209517028616418055245897396929308288142081770567772282156137094099553921999692771014598688 : Int) * 3) * (496715775994187753253696502444771149636866527963409493981215292027898791123614870311349873458722315 : Int) = (169635342540912946367650222727487780141597130796551601894844046165436691140758878770142728834172793 : Int) * 3 * 496715775994187753253696502444771149636866527963409493981215292027898791123614870311349873458722315 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G033082P08LogY ^ 2) * q11EdgeS001G033082P08LogH2)) = N3.frac (169635342540912946367650222727487780141597130796551601894844046165436691140758878770142728834172793) (496715775994187753253696502444771149636866527963409493981215292027898791123614870311349873458722315) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (496715775994187753253696502444771149636866527963409493981215292027898791123614870311349873458722315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (496715775994187753253696502444771149636866527963409493981215292027898791123614870311349873458722315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (169635342540912946367650222727487780141597130796551601894844046165436691140758878770142728834172793 : Int) * 496715775994187753253696502444771149636866527963409493981215292027898791123614870311349873458722315 = (169635342540912946367650222727487780141597130796551601894844046165436691140758878770142728834172793 : Int) * 496715775994187753253696502444771149636866527963409493981215292027898791123614870311349873458722315 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G033082P08LogY ^ 2) * q11EdgeS001G033082P08LogH2)) = q11EdgeS001G033082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082P08LogY ^ 2) 1 4 q11EdgeS001G033082P08LogH2 q11EdgeS001G033082P08LogH1 q11EdgeS001G033082P08LogH2_exact hBridge32
theorem q11EdgeS001G033082P08LogH0_exact : hsum (q11EdgeS001G033082P08LogY ^ 2) 0 6 = q11EdgeS001G033082P08LogH0 := by
  have hBridge1 : q11EdgeS001G033082P08LogY = N3.frac (-365504730041) (1833518525511) := rfl
  have hInt2 : (1833518525511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833518525511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3361790183392031557811121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365504730041 : Int) * (-365504730041 : Int) * (3361790183392031557811121 : Int) = (133593707682344287861681 : Int) * 1833518525511 * 1833518525511 := rfl
  have hBridge6 : (q11EdgeS001G033082P08LogY * q11EdgeS001G033082P08LogY) = N3.frac (133593707682344287861681) (3361790183392031557811121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P08LogY ^ 2) = (q11EdgeS001G033082P08LogY * q11EdgeS001G033082P08LogY) := pow_two q11EdgeS001G033082P08LogY
  have hBridge8 : (q11EdgeS001G033082P08LogY ^ 2) = N3.frac (133593707682344287861681) (3361790183392031557811121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P08LogH0 = N3.frac (1692516434037220780071262597626667853974330411464661451747062175560783363342989322905110925799559777483158933488749195310148) (1669854219673215713399464455178827170996611409649011009298331433131114949970380189893083970503314117175621950089806757865115) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082P08LogH1 = N3.frac (169635342540912946367650222727487780141597130796551601894844046165436691140758878770142728834172793) (496715775994187753253696502444771149636866527963409493981215292027898791123614870311349873458722315) := rfl
  have hInt19 : (3361790183392031557811121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (496715775994187753253696502444771149636866527963409493981215292027898791123614870311349873458722315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1669854219673215713399464455178827170996611409649011009298331433131114949970380189893083970503314117175621950089806757865115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133593707682344287861681 : Int) * (169635342540912946367650222727487780141597130796551601894844046165436691140758878770142728834172793 : Int) * (1669854219673215713399464455178827170996611409649011009298331433131114949970380189893083970503314117175621950089806757865115 : Int) = (22662214364005066671798142447840682977719001815650442448730742429668413372609133012026955296245660307536983398942437445033 : Int) * 3361790183392031557811121 * 496715775994187753253696502444771149636866527963409493981215292027898791123614870311349873458722315 := rfl
  have hBridge23 : ((q11EdgeS001G033082P08LogY ^ 2) * q11EdgeS001G033082P08LogH1) = N3.frac (22662214364005066671798142447840682977719001815650442448730742429668413372609133012026955296245660307536983398942437445033) (1669854219673215713399464455178827170996611409649011009298331433131114949970380189893083970503314117175621950089806757865115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1669854219673215713399464455178827170996611409649011009298331433131114949970380189893083970503314117175621950089806757865115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1669854219673215713399464455178827170996611409649011009298331433131114949970380189893083970503314117175621950089806757865115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1669854219673215713399464455178827170996611409649011009298331433131114949970380189893083970503314117175621950089806757865115 + (22662214364005066671798142447840682977719001815650442448730742429668413372609133012026955296245660307536983398942437445033 : Int) * 1) * (1669854219673215713399464455178827170996611409649011009298331433131114949970380189893083970503314117175621950089806757865115 : Int) = (1692516434037220780071262597626667853974330411464661451747062175560783363342989322905110925799559777483158933488749195310148 : Int) * 1 * 1669854219673215713399464455178827170996611409649011009298331433131114949970380189893083970503314117175621950089806757865115 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G033082P08LogY ^ 2) * q11EdgeS001G033082P08LogH1)) = N3.frac (1692516434037220780071262597626667853974330411464661451747062175560783363342989322905110925799559777483158933488749195310148) (1669854219673215713399464455178827170996611409649011009298331433131114949970380189893083970503314117175621950089806757865115) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1669854219673215713399464455178827170996611409649011009298331433131114949970380189893083970503314117175621950089806757865115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1669854219673215713399464455178827170996611409649011009298331433131114949970380189893083970503314117175621950089806757865115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1692516434037220780071262597626667853974330411464661451747062175560783363342989322905110925799559777483158933488749195310148 : Int) * 1669854219673215713399464455178827170996611409649011009298331433131114949970380189893083970503314117175621950089806757865115 = (1692516434037220780071262597626667853974330411464661451747062175560783363342989322905110925799559777483158933488749195310148 : Int) * 1669854219673215713399464455178827170996611409649011009298331433131114949970380189893083970503314117175621950089806757865115 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G033082P08LogY ^ 2) * q11EdgeS001G033082P08LogH1)) = q11EdgeS001G033082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082P08LogY ^ 2) 0 5 q11EdgeS001G033082P08LogH1 q11EdgeS001G033082P08LogH0 q11EdgeS001G033082P08LogH1_exact hBridge32
theorem q11EdgeS001G033082P08LogP0_exact : (q11EdgeS001G033082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G033082P08LogP0 := by
  have hBridge1 : q11EdgeS001G033082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G033082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G033082P08LogP1_exact : (q11EdgeS001G033082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G033082P08LogP1 := by
  have hBridge1 : q11EdgeS001G033082P08LogP1 = N3.frac (133593707682344287861681) (3361790183392031557811121) := rfl
  have hBridge2 : q11EdgeS001G033082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G033082P08LogY = N3.frac (-365504730041) (1833518525511) := rfl
  have hInt4 : (1833518525511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833518525511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3361790183392031557811121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365504730041 : Int) * (-365504730041 : Int) * (3361790183392031557811121 : Int) = (133593707682344287861681 : Int) * 1833518525511 * 1833518525511 := rfl
  have hBridge8 : (q11EdgeS001G033082P08LogY * q11EdgeS001G033082P08LogY) = N3.frac (133593707682344287861681) (3361790183392031557811121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P08LogY ^ 2) = (q11EdgeS001G033082P08LogY * q11EdgeS001G033082P08LogY) := pow_two q11EdgeS001G033082P08LogY
  have hBridge10 : (q11EdgeS001G033082P08LogY ^ 2) = N3.frac (133593707682344287861681) (3361790183392031557811121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3361790183392031557811121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3361790183392031557811121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (133593707682344287861681 : Int) * (3361790183392031557811121 : Int) = (133593707682344287861681 : Int) * 1 * 3361790183392031557811121 := rfl
  have hBridge15 : (q11EdgeS001G033082P08LogP0 * (q11EdgeS001G033082P08LogY ^ 2)) = N3.frac (133593707682344287861681) (3361790183392031557811121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3361790183392031557811121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3361790183392031557811121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (133593707682344287861681 : Int) * 3361790183392031557811121 = (133593707682344287861681 : Int) * 3361790183392031557811121 := rfl
  have hBridge19 : (q11EdgeS001G033082P08LogP0 * (q11EdgeS001G033082P08LogY ^ 2)) = q11EdgeS001G033082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P08LogY ^ 2) 0 q11EdgeS001G033082P08LogP0 q11EdgeS001G033082P08LogP1 q11EdgeS001G033082P08LogP0_exact hBridge19
theorem q11EdgeS001G033082P08LogP2_exact : (q11EdgeS001G033082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G033082P08LogP2 := by
  have hBridge1 : q11EdgeS001G033082P08LogP2 = N3.frac (17847278732315655197027863260398584875388145761) (11301633237151029174104935834370100306748711276641) := rfl
  have hBridge2 : q11EdgeS001G033082P08LogP1 = N3.frac (133593707682344287861681) (3361790183392031557811121) := rfl
  have hBridge3 : q11EdgeS001G033082P08LogY = N3.frac (-365504730041) (1833518525511) := rfl
  have hInt4 : (1833518525511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833518525511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3361790183392031557811121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365504730041 : Int) * (-365504730041 : Int) * (3361790183392031557811121 : Int) = (133593707682344287861681 : Int) * 1833518525511 * 1833518525511 := rfl
  have hBridge8 : (q11EdgeS001G033082P08LogY * q11EdgeS001G033082P08LogY) = N3.frac (133593707682344287861681) (3361790183392031557811121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P08LogY ^ 2) = (q11EdgeS001G033082P08LogY * q11EdgeS001G033082P08LogY) := pow_two q11EdgeS001G033082P08LogY
  have hBridge10 : (q11EdgeS001G033082P08LogY ^ 2) = N3.frac (133593707682344287861681) (3361790183392031557811121) := hBridge9.trans hBridge8
  have hInt11 : (3361790183392031557811121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3361790183392031557811121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11301633237151029174104935834370100306748711276641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (133593707682344287861681 : Int) * (133593707682344287861681 : Int) * (11301633237151029174104935834370100306748711276641 : Int) = (17847278732315655197027863260398584875388145761 : Int) * 3361790183392031557811121 * 3361790183392031557811121 := rfl
  have hBridge15 : (q11EdgeS001G033082P08LogP1 * (q11EdgeS001G033082P08LogY ^ 2)) = N3.frac (17847278732315655197027863260398584875388145761) (11301633237151029174104935834370100306748711276641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11301633237151029174104935834370100306748711276641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11301633237151029174104935834370100306748711276641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17847278732315655197027863260398584875388145761 : Int) * 11301633237151029174104935834370100306748711276641 = (17847278732315655197027863260398584875388145761 : Int) * 11301633237151029174104935834370100306748711276641 := rfl
  have hBridge19 : (q11EdgeS001G033082P08LogP1 * (q11EdgeS001G033082P08LogY ^ 2)) = q11EdgeS001G033082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P08LogY ^ 2) 1 q11EdgeS001G033082P08LogP1 q11EdgeS001G033082P08LogP2 q11EdgeS001G033082P08LogP1_exact hBridge19
theorem q11EdgeS001G033082P08LogP3_exact : (q11EdgeS001G033082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G033082P08LogP3 := by
  have hBridge1 : q11EdgeS001G033082P08LogP3 = N3.frac (2384284137890297768775618224940061212437569430757547208550950234484241) (37993719672951437649622831364058279211215480414124096035738350399457324561) := rfl
  have hBridge2 : q11EdgeS001G033082P08LogP2 = N3.frac (17847278732315655197027863260398584875388145761) (11301633237151029174104935834370100306748711276641) := rfl
  have hBridge3 : q11EdgeS001G033082P08LogY = N3.frac (-365504730041) (1833518525511) := rfl
  have hInt4 : (1833518525511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833518525511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3361790183392031557811121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365504730041 : Int) * (-365504730041 : Int) * (3361790183392031557811121 : Int) = (133593707682344287861681 : Int) * 1833518525511 * 1833518525511 := rfl
  have hBridge8 : (q11EdgeS001G033082P08LogY * q11EdgeS001G033082P08LogY) = N3.frac (133593707682344287861681) (3361790183392031557811121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P08LogY ^ 2) = (q11EdgeS001G033082P08LogY * q11EdgeS001G033082P08LogY) := pow_two q11EdgeS001G033082P08LogY
  have hBridge10 : (q11EdgeS001G033082P08LogY ^ 2) = N3.frac (133593707682344287861681) (3361790183392031557811121) := hBridge9.trans hBridge8
  have hInt11 : (11301633237151029174104935834370100306748711276641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3361790183392031557811121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (37993719672951437649622831364058279211215480414124096035738350399457324561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17847278732315655197027863260398584875388145761 : Int) * (133593707682344287861681 : Int) * (37993719672951437649622831364058279211215480414124096035738350399457324561 : Int) = (2384284137890297768775618224940061212437569430757547208550950234484241 : Int) * 11301633237151029174104935834370100306748711276641 * 3361790183392031557811121 := rfl
  have hBridge15 : (q11EdgeS001G033082P08LogP2 * (q11EdgeS001G033082P08LogY ^ 2)) = N3.frac (2384284137890297768775618224940061212437569430757547208550950234484241) (37993719672951437649622831364058279211215480414124096035738350399457324561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37993719672951437649622831364058279211215480414124096035738350399457324561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (37993719672951437649622831364058279211215480414124096035738350399457324561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2384284137890297768775618224940061212437569430757547208550950234484241 : Int) * 37993719672951437649622831364058279211215480414124096035738350399457324561 = (2384284137890297768775618224940061212437569430757547208550950234484241 : Int) * 37993719672951437649622831364058279211215480414124096035738350399457324561 := rfl
  have hBridge19 : (q11EdgeS001G033082P08LogP2 * (q11EdgeS001G033082P08LogY ^ 2)) = q11EdgeS001G033082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P08LogY ^ 2) 2 q11EdgeS001G033082P08LogP2 q11EdgeS001G033082P08LogP3 q11EdgeS001G033082P08LogP2_exact hBridge19
theorem q11EdgeS001G033082P08LogP4_exact : (q11EdgeS001G033082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G033082P08LogP4 := by
  have hBridge1 : q11EdgeS001G033082P08LogP4 = N3.frac (318525358148966700393220945360842382553724579746426280655495224749401465404410586881782269121) (127726913827076850836664814914369724192337107190591012738026789378602546288929538080061396032242881) := rfl
  have hBridge2 : q11EdgeS001G033082P08LogP3 = N3.frac (2384284137890297768775618224940061212437569430757547208550950234484241) (37993719672951437649622831364058279211215480414124096035738350399457324561) := rfl
  have hBridge3 : q11EdgeS001G033082P08LogY = N3.frac (-365504730041) (1833518525511) := rfl
  have hInt4 : (1833518525511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833518525511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3361790183392031557811121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365504730041 : Int) * (-365504730041 : Int) * (3361790183392031557811121 : Int) = (133593707682344287861681 : Int) * 1833518525511 * 1833518525511 := rfl
  have hBridge8 : (q11EdgeS001G033082P08LogY * q11EdgeS001G033082P08LogY) = N3.frac (133593707682344287861681) (3361790183392031557811121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P08LogY ^ 2) = (q11EdgeS001G033082P08LogY * q11EdgeS001G033082P08LogY) := pow_two q11EdgeS001G033082P08LogY
  have hBridge10 : (q11EdgeS001G033082P08LogY ^ 2) = N3.frac (133593707682344287861681) (3361790183392031557811121) := hBridge9.trans hBridge8
  have hInt11 : (37993719672951437649622831364058279211215480414124096035738350399457324561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3361790183392031557811121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (127726913827076850836664814914369724192337107190591012738026789378602546288929538080061396032242881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2384284137890297768775618224940061212437569430757547208550950234484241 : Int) * (133593707682344287861681 : Int) * (127726913827076850836664814914369724192337107190591012738026789378602546288929538080061396032242881 : Int) = (318525358148966700393220945360842382553724579746426280655495224749401465404410586881782269121 : Int) * 37993719672951437649622831364058279211215480414124096035738350399457324561 * 3361790183392031557811121 := rfl
  have hBridge15 : (q11EdgeS001G033082P08LogP3 * (q11EdgeS001G033082P08LogY ^ 2)) = N3.frac (318525358148966700393220945360842382553724579746426280655495224749401465404410586881782269121) (127726913827076850836664814914369724192337107190591012738026789378602546288929538080061396032242881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (127726913827076850836664814914369724192337107190591012738026789378602546288929538080061396032242881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (127726913827076850836664814914369724192337107190591012738026789378602546288929538080061396032242881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (318525358148966700393220945360842382553724579746426280655495224749401465404410586881782269121 : Int) * 127726913827076850836664814914369724192337107190591012738026789378602546288929538080061396032242881 = (318525358148966700393220945360842382553724579746426280655495224749401465404410586881782269121 : Int) * 127726913827076850836664814914369724192337107190591012738026789378602546288929538080061396032242881 := rfl
  have hBridge19 : (q11EdgeS001G033082P08LogP3 * (q11EdgeS001G033082P08LogY ^ 2)) = q11EdgeS001G033082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P08LogY ^ 2) 3 q11EdgeS001G033082P08LogP3 q11EdgeS001G033082P08LogP4 q11EdgeS001G033082P08LogP3_exact hBridge19
theorem q11EdgeS001G033082P08LogP5_exact : (q11EdgeS001G033082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G033082P08LogP5 := by
  have hBridge1 : q11EdgeS001G033082P08LogP5 = N3.frac (42552983585967078397132315862514127485305163927820669437715827867486813499650341796999576770985216174491889165452401) (429391085058826897731290859903126986827700076766888545248142368519429558563812048829650163843709344416588501451664594879601) := rfl
  have hBridge2 : q11EdgeS001G033082P08LogP4 = N3.frac (318525358148966700393220945360842382553724579746426280655495224749401465404410586881782269121) (127726913827076850836664814914369724192337107190591012738026789378602546288929538080061396032242881) := rfl
  have hBridge3 : q11EdgeS001G033082P08LogY = N3.frac (-365504730041) (1833518525511) := rfl
  have hInt4 : (1833518525511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833518525511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3361790183392031557811121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365504730041 : Int) * (-365504730041 : Int) * (3361790183392031557811121 : Int) = (133593707682344287861681 : Int) * 1833518525511 * 1833518525511 := rfl
  have hBridge8 : (q11EdgeS001G033082P08LogY * q11EdgeS001G033082P08LogY) = N3.frac (133593707682344287861681) (3361790183392031557811121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P08LogY ^ 2) = (q11EdgeS001G033082P08LogY * q11EdgeS001G033082P08LogY) := pow_two q11EdgeS001G033082P08LogY
  have hBridge10 : (q11EdgeS001G033082P08LogY ^ 2) = N3.frac (133593707682344287861681) (3361790183392031557811121) := hBridge9.trans hBridge8
  have hInt11 : (127726913827076850836664814914369724192337107190591012738026789378602546288929538080061396032242881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3361790183392031557811121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (429391085058826897731290859903126986827700076766888545248142368519429558563812048829650163843709344416588501451664594879601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (318525358148966700393220945360842382553724579746426280655495224749401465404410586881782269121 : Int) * (133593707682344287861681 : Int) * (429391085058826897731290859903126986827700076766888545248142368519429558563812048829650163843709344416588501451664594879601 : Int) = (42552983585967078397132315862514127485305163927820669437715827867486813499650341796999576770985216174491889165452401 : Int) * 127726913827076850836664814914369724192337107190591012738026789378602546288929538080061396032242881 * 3361790183392031557811121 := rfl
  have hBridge15 : (q11EdgeS001G033082P08LogP4 * (q11EdgeS001G033082P08LogY ^ 2)) = N3.frac (42552983585967078397132315862514127485305163927820669437715827867486813499650341796999576770985216174491889165452401) (429391085058826897731290859903126986827700076766888545248142368519429558563812048829650163843709344416588501451664594879601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (429391085058826897731290859903126986827700076766888545248142368519429558563812048829650163843709344416588501451664594879601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (429391085058826897731290859903126986827700076766888545248142368519429558563812048829650163843709344416588501451664594879601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42552983585967078397132315862514127485305163927820669437715827867486813499650341796999576770985216174491889165452401 : Int) * 429391085058826897731290859903126986827700076766888545248142368519429558563812048829650163843709344416588501451664594879601 = (42552983585967078397132315862514127485305163927820669437715827867486813499650341796999576770985216174491889165452401 : Int) * 429391085058826897731290859903126986827700076766888545248142368519429558563812048829650163843709344416588501451664594879601 := rfl
  have hBridge19 : (q11EdgeS001G033082P08LogP4 * (q11EdgeS001G033082P08LogY ^ 2)) = q11EdgeS001G033082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P08LogY ^ 2) 4 q11EdgeS001G033082P08LogP4 q11EdgeS001G033082P08LogP5 q11EdgeS001G033082P08LogP4_exact hBridge19
theorem q11EdgeS001G033082P08LogP6_exact : (q11EdgeS001G033082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G033082P08LogP6 := by
  have hBridge1 : q11EdgeS001G033082P08LogP6 = N3.frac (5684810850195280464389031009272215622817868286474934604818216167220807925651364876483007104239186192026792244769770339976496140759277346081) (1443522734586817098275218056355039090862126545933538307376970069881316142538405165504076704464009194720762236025045098079835222015382845432093842721) := rfl
  have hBridge2 : q11EdgeS001G033082P08LogP5 = N3.frac (42552983585967078397132315862514127485305163927820669437715827867486813499650341796999576770985216174491889165452401) (429391085058826897731290859903126986827700076766888545248142368519429558563812048829650163843709344416588501451664594879601) := rfl
  have hBridge3 : q11EdgeS001G033082P08LogY = N3.frac (-365504730041) (1833518525511) := rfl
  have hInt4 : (1833518525511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833518525511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3361790183392031557811121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365504730041 : Int) * (-365504730041 : Int) * (3361790183392031557811121 : Int) = (133593707682344287861681 : Int) * 1833518525511 * 1833518525511 := rfl
  have hBridge8 : (q11EdgeS001G033082P08LogY * q11EdgeS001G033082P08LogY) = N3.frac (133593707682344287861681) (3361790183392031557811121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P08LogY ^ 2) = (q11EdgeS001G033082P08LogY * q11EdgeS001G033082P08LogY) := pow_two q11EdgeS001G033082P08LogY
  have hBridge10 : (q11EdgeS001G033082P08LogY ^ 2) = N3.frac (133593707682344287861681) (3361790183392031557811121) := hBridge9.trans hBridge8
  have hInt11 : (429391085058826897731290859903126986827700076766888545248142368519429558563812048829650163843709344416588501451664594879601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3361790183392031557811121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1443522734586817098275218056355039090862126545933538307376970069881316142538405165504076704464009194720762236025045098079835222015382845432093842721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42552983585967078397132315862514127485305163927820669437715827867486813499650341796999576770985216174491889165452401 : Int) * (133593707682344287861681 : Int) * (1443522734586817098275218056355039090862126545933538307376970069881316142538405165504076704464009194720762236025045098079835222015382845432093842721 : Int) = (5684810850195280464389031009272215622817868286474934604818216167220807925651364876483007104239186192026792244769770339976496140759277346081 : Int) * 429391085058826897731290859903126986827700076766888545248142368519429558563812048829650163843709344416588501451664594879601 * 3361790183392031557811121 := rfl
  have hBridge15 : (q11EdgeS001G033082P08LogP5 * (q11EdgeS001G033082P08LogY ^ 2)) = N3.frac (5684810850195280464389031009272215622817868286474934604818216167220807925651364876483007104239186192026792244769770339976496140759277346081) (1443522734586817098275218056355039090862126545933538307376970069881316142538405165504076704464009194720762236025045098079835222015382845432093842721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1443522734586817098275218056355039090862126545933538307376970069881316142538405165504076704464009194720762236025045098079835222015382845432093842721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1443522734586817098275218056355039090862126545933538307376970069881316142538405165504076704464009194720762236025045098079835222015382845432093842721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5684810850195280464389031009272215622817868286474934604818216167220807925651364876483007104239186192026792244769770339976496140759277346081 : Int) * 1443522734586817098275218056355039090862126545933538307376970069881316142538405165504076704464009194720762236025045098079835222015382845432093842721 = (5684810850195280464389031009272215622817868286474934604818216167220807925651364876483007104239186192026792244769770339976496140759277346081 : Int) * 1443522734586817098275218056355039090862126545933538307376970069881316142538405165504076704464009194720762236025045098079835222015382845432093842721 := rfl
  have hBridge19 : (q11EdgeS001G033082P08LogP5 * (q11EdgeS001G033082P08LogY ^ 2)) = q11EdgeS001G033082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P08LogY ^ 2) 5 q11EdgeS001G033082P08LogP5 q11EdgeS001G033082P08LogP6 q11EdgeS001G033082P08LogP5_exact hBridge19
def q11EdgeS001G033082P08LogPositive : QI := ⟨((158903740211 : Rat) / 549755813888), ((79451871005 : Rat) / 274877906944)⟩
theorem q11EdgeS001G033082P08LogPositive_exact : logPos q11EdgeS001G033082P08LogArgument q11EdgeS001G033082P08LogK = q11EdgeS001G033082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G033082P08LogArgument q11EdgeS001G033082P08LogK q11EdgeS001G033082P08LogDown q11EdgeS001G033082P08LogUp q11EdgeS001G033082P08LogY q11EdgeS001G033082P08LogH0 q11EdgeS001G033082P08LogP6 q11EdgeS001G033082P08LogPositive
    q11EdgeS001G033082P08LogDown_exact q11EdgeS001G033082P08LogUp_exact q11EdgeS001G033082P08LogY_exact q11EdgeS001G033082P08LogH0_exact q11EdgeS001G033082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082P08LogDown = N3.frac (734006897735) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G033082P08LogUp = N3.frac (91750862217) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G033082P08LogY = N3.frac (-365504730041) (1833518525511) := rfl
  have hBridge7 : q11EdgeS001G033082P08LogH0 = N3.frac (1692516434037220780071262597626667853974330411464661451747062175560783363342989322905110925799559777483158933488749195310148) (1669854219673215713399464455178827170996611409649011009298331433131114949970380189893083970503314117175621950089806757865115) := rfl
  have hBridge8 : q11EdgeS001G033082P08LogP6 = N3.frac (5684810850195280464389031009272215622817868286474934604818216167220807925651364876483007104239186192026792244769770339976496140759277346081) (1443522734586817098275218056355039090862126545933538307376970069881316142538405165504076704464009194720762236025045098079835222015382845432093842721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (734006897735 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 734006897734 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G033082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1833518525511 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1833518525510 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-365504730041 : Int) * 1 < (0 : Int) * 1833518525511 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 365504730040 rfl
  have hBridge16 : q11EdgeS001G033082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G033082P08LogY) = N3.frac (365504730041) (1833518525511) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-365504730041) (1833518525511))
  have hInt18 : (1833518525511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1669854219673215713399464455178827170996611409649011009298331433131114949970380189893083970503314117175621950089806757865115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3061708646673555963092022033196538142392010416197093863808082559987145377005140018896851506333745916662717037763028920711769057024448765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-365504730041 : Int) * (1692516434037220780071262597626667853974330411464661451747062175560783363342989322905110925799559777483158933488749195310148 : Int) * (3061708646673555963092022033196538142392010416197093863808082559987145377005140018896851506333745916662717037763028920711769057024448765 : Int) = (-618622762312730364965862268487555641269260445986127535332269108293186271005163327758377946793527678545624036408702748942591628007756068 : Int) * 1833518525511 * 1669854219673215713399464455178827170996611409649011009298331433131114949970380189893083970503314117175621950089806757865115 := rfl
  have hBridge22 : (q11EdgeS001G033082P08LogY * q11EdgeS001G033082P08LogH0) = N3.frac (-618622762312730364965862268487555641269260445986127535332269108293186271005163327758377946793527678545624036408702748942591628007756068) (3061708646673555963092022033196538142392010416197093863808082559987145377005140018896851506333745916662717037763028920711769057024448765) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3061708646673555963092022033196538142392010416197093863808082559987145377005140018896851506333745916662717037763028920711769057024448765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3061708646673555963092022033196538142392010416197093863808082559987145377005140018896851506333745916662717037763028920711769057024448765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-618622762312730364965862268487555641269260445986127535332269108293186271005163327758377946793527678545624036408702748942591628007756068 : Int) * (3061708646673555963092022033196538142392010416197093863808082559987145377005140018896851506333745916662717037763028920711769057024448765 : Int) = (-1237245524625460729931724536975111282538520891972255070664538216586372542010326655516755893587055357091248072817405497885183256015512136 : Int) * 1 * 3061708646673555963092022033196538142392010416197093863808082559987145377005140018896851506333745916662717037763028920711769057024448765 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G033082P08LogY * q11EdgeS001G033082P08LogH0)) = N3.frac (-1237245524625460729931724536975111282538520891972255070664538216586372542010326655516755893587055357091248072817405497885183256015512136) (3061708646673555963092022033196538142392010416197093863808082559987145377005140018896851506333745916662717037763028920711769057024448765) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1833518525511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1443522734586817098275218056355039090862126545933538307376970069881316142538405165504076704464009194720762236025045098079835222015382845432093842721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2646725675861227487848221391960094576992292218293952570344856856567569404435058943744540640228294250271958460374652053898617853631488080516816324183189860155431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (365504730041 : Int) * (5684810850195280464389031009272215622817868286474934604818216167220807925651364876483007104239186192026792244769770339976496140759277346081 : Int) * (2646725675861227487848221391960094576992292218293952570344856856567569404435058943744540640228294250271958460374652053898617853631488080516816324183189860155431 : Int) = (2077825255134773678268793893045618939099987627759116224247211118079223114103115318262110821158828895810287486063767302310678012213298003145582834319321 : Int) * 1833518525511 * 1443522734586817098275218056355039090862126545933538307376970069881316142538405165504076704464009194720762236025045098079835222015382845432093842721 := rfl
  have hBridge32 : ((-q11EdgeS001G033082P08LogY) * q11EdgeS001G033082P08LogP6) = N3.frac (2077825255134773678268793893045618939099987627759116224247211118079223114103115318262110821158828895810287486063767302310678012213298003145582834319321) (2646725675861227487848221391960094576992292218293952570344856856567569404435058943744540640228294250271958460374652053898617853631488080516816324183189860155431) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1833518525511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1833518525511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3361790183392031557811121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-365504730041 : Int) * (-365504730041 : Int) * (3361790183392031557811121 : Int) = (133593707682344287861681 : Int) * 1833518525511 * 1833518525511 := rfl
  have hBridge37 : (q11EdgeS001G033082P08LogY * q11EdgeS001G033082P08LogY) = N3.frac (133593707682344287861681) (3361790183392031557811121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G033082P08LogY ^ 2) = (q11EdgeS001G033082P08LogY * q11EdgeS001G033082P08LogY) := pow_two q11EdgeS001G033082P08LogY
  have hBridge39 : (q11EdgeS001G033082P08LogY ^ 2) = N3.frac (133593707682344287861681) (3361790183392031557811121) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3361790183392031557811121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3361790183392031557811121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3361790183392031557811121 - (133593707682344287861681 : Int) * 1) * (3361790183392031557811121 : Int) = (3228196475709687269949440 : Int) * 1 * 3361790183392031557811121 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G033082P08LogY ^ 2)) = N3.frac (3228196475709687269949440) (3361790183392031557811121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2646725675861227487848221391960094576992292218293952570344856856567569404435058943744540640228294250271958460374652053898617853631488080516816324183189860155431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3361790183392031557811121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2541547816159229867984720438995863505585226739631898097426648379583039211824131932690308043530309267867876384967127410582218902922249808525447008253745393827840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3228196475709687269949440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2077825255134773678268793893045618939099987627759116224247211118079223114103115318262110821158828895810287486063767302310678012213298003145582834319321 : Int) * 3361790183392031557811121 * (2541547816159229867984720438995863505585226739631898097426648379583039211824131932690308043530309267867876384967127410582218902922249808525447008253745393827840 : Int) = (2077825255134773678268793893045618939099987627759116224247211118079223114103115318262110821158828895810287486063767302310678012213298003145582834319321 : Int) * 2646725675861227487848221391960094576992292218293952570344856856567569404435058943744540640228294250271958460374652053898617853631488080516816324183189860155431 * (3228196475709687269949440 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G033082P08LogY) * q11EdgeS001G033082P08LogP6) / ((1 : Rat) - (q11EdgeS001G033082P08LogY ^ 2))) = N3.frac (2077825255134773678268793893045618939099987627759116224247211118079223114103115318262110821158828895810287486063767302310678012213298003145582834319321) (2541547816159229867984720438995863505585226739631898097426648379583039211824131932690308043530309267867876384967127410582218902922249808525447008253745393827840) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2541547816159229867984720438995863505585226739631898097426648379583039211824131932690308043530309267867876384967127410582218902922249808525447008253745393827840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1270773908079614933992360219497931752792613369815949048713324189791519605912065966345154021765154633933938192483563705291109451461124904262723504126872696913920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2077825255134773678268793893045618939099987627759116224247211118079223114103115318262110821158828895810287486063767302310678012213298003145582834319321 : Int) * (1270773908079614933992360219497931752792613369815949048713324189791519605912065966345154021765154633933938192483563705291109451461124904262723504126872696913920 : Int) = (2077825255134773678268793893045618939099987627759116224247211118079223114103115318262110821158828895810287486063767302310678012213298003145582834319321 : Int) * 1 * 2541547816159229867984720438995863505585226739631898097426648379583039211824131932690308043530309267867876384967127410582218902922249808525447008253745393827840 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G033082P08LogY) * q11EdgeS001G033082P08LogP6) / ((1 : Rat) - (q11EdgeS001G033082P08LogY ^ 2)))) = N3.frac (2077825255134773678268793893045618939099987627759116224247211118079223114103115318262110821158828895810287486063767302310678012213298003145582834319321) (1270773908079614933992360219497931752792613369815949048713324189791519605912065966345154021765154633933938192483563705291109451461124904262723504126872696913920) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G033082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G033082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G033082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G033082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((91750862217 : Int) * 1099511627776 - (734006897735 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G033082P08LogUp - q11EdgeS001G033082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (734006897735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (734006897735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (734006897735 : Int) = (1 : Int) * 1099511627776 * (734006897735 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G033082P08LogUp - q11EdgeS001G033082P08LogDown) / q11EdgeS001G033082P08LogDown) = N3.frac (1) (734006897735) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3061708646673555963092022033196538142392010416197093863808082559987145377005140018896851506333745916662717037763028920711769057024448765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1270773908079614933992360219497931752792613369815949048713324189791519605912065966345154021765154633933938192483563705291109451461124904262723504126872696913920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (8895417356557304537946521536485522269548293588711643340993269328540637241384461764416078152356082437537567347384945937037766160227874329839064528888108878397440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1237245524625460729931724536975111282538520891972255070664538216586372542010326655516755893587055357091248072817405497885183256015512136 : Int) * 1270773908079614933992360219497931752792613369815949048713324189791519605912065966345154021765154633933938192483563705291109451461124904262723504126872696913920 - (2077825255134773678268793893045618939099987627759116224247211118079223114103115318262110821158828895810287486063767302310678012213298003145582834319321 : Int) * 3061708646673555963092022033196538142392010416197093863808082559987145377005140018896851506333745916662717037763028920711769057024448765) * (8895417356557304537946521536485522269548293588711643340993269328540637241384461764416078152356082437537567347384945937037766160227874329839064528888108878397440 : Int) = (-3594664492509922665964029152495363136519836061676083991236884230679611159123982286046260675250749568870404805649616294825493796137145636766971080042087823998703 : Int) * 3061708646673555963092022033196538142392010416197093863808082559987145377005140018896851506333745916662717037763028920711769057024448765 * 1270773908079614933992360219497931752792613369815949048713324189791519605912065966345154021765154633933938192483563705291109451461124904262723504126872696913920 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G033082P08LogY * q11EdgeS001G033082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G033082P08LogY) * q11EdgeS001G033082P08LogP6) / ((1 : Rat) - (q11EdgeS001G033082P08LogY ^ 2))))) = N3.frac (-3594664492509922665964029152495363136519836061676083991236884230679611159123982286046260675250749568870404805649616294825493796137145636766971080042087823998703) (8895417356557304537946521536485522269548293588711643340993269328540637241384461764416078152356082437537567347384945937037766160227874329839064528888108878397440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G033082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (8895417356557304537946521536485522269548293588711643340993269328540637241384461764416078152356082437537567347384945937037766160227874329839064528888108878397440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (848333106666307882113124993942787386851147993918575605487181599477828716410108734552009406314476245645291075457090944007660499594485695823580220116434944000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3594664492509922665964029152495363136519836061676083991236884230679611159123982286046260675250749568870404805649616294825493796137145636766971080042087823998703 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 8895417356557304537946521536485522269548293588711643340993269328540637241384461764416078152356082437537567347384945937037766160227874329839064528888108878397440) * (848333106666307882113124993942787386851147993918575605487181599477828716410108734552009406314476245645291075457090944007660499594485695823580220116434944000000000000000000000 : Int) = (245205780800988646223605856391983695506191590796903109940898635133919610445856059166139984402317616453835143403937538125765881523767717872491401943651188281777087793868958273 : Int) * 8895417356557304537946521536485522269548293588711643340993269328540637241384461764416078152356082437537567347384945937037766160227874329839064528888108878397440 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G033082P08LogY * q11EdgeS001G033082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G033082P08LogY) * q11EdgeS001G033082P08LogP6) / ((1 : Rat) - (q11EdgeS001G033082P08LogY ^ 2))))) + ((q11EdgeS001G033082P08LogK : Rat) * L2.lo)) = N3.frac (245205780800988646223605856391983695506191590796903109940898635133919610445856059166139984402317616453835143403937538125765881523767717872491401943651188281777087793868958273) (848333106666307882113124993942787386851147993918575605487181599477828716410108734552009406314476245645291075457090944007660499594485695823580220116434944000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3061708646673555963092022033196538142392010416197093863808082559987145377005140018896851506333745916662717037763028920711769057024448765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1270773908079614933992360219497931752792613369815949048713324189791519605912065966345154021765154633933938192483563705291109451461124904262723504126872696913920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (8895417356557304537946521536485522269548293588711643340993269328540637241384461764416078152356082437537567347384945937037766160227874329839064528888108878397440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1237245524625460729931724536975111282538520891972255070664538216586372542010326655516755893587055357091248072817405497885183256015512136 : Int) * 1270773908079614933992360219497931752792613369815949048713324189791519605912065966345154021765154633933938192483563705291109451461124904262723504126872696913920 + (2077825255134773678268793893045618939099987627759116224247211118079223114103115318262110821158828895810287486063767302310678012213298003145582834319321 : Int) * 3061708646673555963092022033196538142392010416197093863808082559987145377005140018896851506333745916662717037763028920711769057024448765) * (8895417356557304537946521536485522269548293588711643340993269328540637241384461764416078152356082437537567347384945937037766160227874329839064528888108878397440 : Int) = (-3594664463420369094077197656732248633881170914276257202609257091218655506014858688602646219581198072646800264305591489932751563787653465780799036003928143528209 : Int) * 3061708646673555963092022033196538142392010416197093863808082559987145377005140018896851506333745916662717037763028920711769057024448765 * 1270773908079614933992360219497931752792613369815949048713324189791519605912065966345154021765154633933938192483563705291109451461124904262723504126872696913920 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G033082P08LogY * q11EdgeS001G033082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G033082P08LogY) * q11EdgeS001G033082P08LogP6) / ((1 : Rat) - (q11EdgeS001G033082P08LogY ^ 2))))) = N3.frac (-3594664463420369094077197656732248633881170914276257202609257091218655506014858688602646219581198072646800264305591489932751563787653465780799036003928143528209) (8895417356557304537946521536485522269548293588711643340993269328540637241384461764416078152356082437537567347384945937037766160227874329839064528888108878397440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (8895417356557304537946521536485522269548293588711643340993269328540637241384461764416078152356082437537567347384945937037766160227874329839064528888108878397440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (734006897735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1779083471311460907589304307297104453909658717742328668198653865708127448276892352883215630471216487507513469476989187407553232045574865967812905777621775679488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-3594664463420369094077197656732248633881170914276257202609257091218655506014858688602646219581198072646800264305591489932751563787653465780799036003928143528209 : Int) * 734006897735 + (1 : Int) * 8895417356557304537946521536485522269548293588711643340993269328540637241384461764416078152356082437537567347384945937037766160227874329839064528888108878397440) * (1779083471311460907589304307297104453909658717742328668198653865708127448276892352883215630471216487507513469476989187407553232045574865967812905777621775679488 : Int) = (-718932892681650022149766006539884777599098771266993392858884208228648975204061996087572582130730439377669383187458717565281876668468640777944938236168959420061 : Int) * 8895417356557304537946521536485522269548293588711643340993269328540637241384461764416078152356082437537567347384945937037766160227874329839064528888108878397440 * 734006897735 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G033082P08LogY * q11EdgeS001G033082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G033082P08LogY) * q11EdgeS001G033082P08LogP6) / ((1 : Rat) - (q11EdgeS001G033082P08LogY ^ 2))))) + ((q11EdgeS001G033082P08LogUp - q11EdgeS001G033082P08LogDown) / q11EdgeS001G033082P08LogDown)) = N3.frac (-718932892681650022149766006539884777599098771266993392858884208228648975204061996087572582130730439377669383187458717565281876668468640777944938236168959420061) (1779083471311460907589304307297104453909658717742328668198653865708127448276892352883215630471216487507513469476989187407553232045574865967812905777621775679488) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G033082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1779083471311460907589304307297104453909658717742328668198653865708127448276892352883215630471216487507513469476989187407553232045574865967812905777621775679488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (848333106666307882113124993942787386851147993918575605487181599477828716410108734552009406314476245645291075457090944007660499594485695823580220116434944000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-718932892681650022149766006539884777599098771266993392858884208228648975204061996087572582130730439377669383187458717565281876668468640777944938236168959420061 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1779083471311460907589304307297104453909658717742328668198653865708127448276892352883215630471216487507513469476989187407553232045574865967812905777621775679488) * (848333106666307882113124993942787386851147993918575605487181599477828716410108734552009406314476245645291075457090944007660499594485695823580220116434944000000000000000000000 : Int) = (245205783576340414261792362391786909871415353965009432154263377711003000342693825330627670734875469556182895771403395577836306570897098939222297464955404783798597396309611967 : Int) * 1779083471311460907589304307297104453909658717742328668198653865708127448276892352883215630471216487507513469476989187407553232045574865967812905777621775679488 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G033082P08LogY * q11EdgeS001G033082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G033082P08LogY) * q11EdgeS001G033082P08LogP6) / ((1 : Rat) - (q11EdgeS001G033082P08LogY ^ 2))))) + ((q11EdgeS001G033082P08LogUp - q11EdgeS001G033082P08LogDown) / q11EdgeS001G033082P08LogDown)) + ((q11EdgeS001G033082P08LogK : Rat) * L2.hi)) = N3.frac (245205783576340414261792362391786909871415353965009432154263377711003000342693825330627670734875469556182895771403395577836306570897098939222297464955404783798597396309611967) (848333106666307882113124993942787386851147993918575605487181599477828716410108734552009406314476245645291075457090944007660499594485695823580220116434944000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (848333106666307882113124993942787386851147993918575605487181599477828716410108734552009406314476245645291075457090944007660499594485695823580220116434944000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (317807480422 : Int) * 848333106666307882113124993942787386851147993918575605487181599477828716410108734552009406314476245645291075457090944007660499594485695823580220116434944000000000000000000000 ≤ (245205780800988646223605856391983695506191590796903109940898635133919610445856059166139984402317616453835143403937538125765881523767717872491401943651188281777087793868958273 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 392995587720214936085216328859895978123547627879883524303959418875986948526215134823740321016813062196997143702842157984154995892230993027859230736715990217719063583651790848 rfl
  have hInt115 : (245205780800988646223605856391983695506191590796903109940898635133919610445856059166139984402317616453835143403937538125765881523767717872491401943651188281777087793868958273 : Int) * 1099511627776 < ((317807480422 : Int)+1) * 848333106666307882113124993942787386851147993918575605487181599477828716410108734552009406314476245645291075457090944007660499594485695823580220116434944000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 455337518946092946027908665082891408727600366038692081183222180601841767883893599728269085297663183448293931754248786023505503702254702795720989379718953782280936416348209151 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G033082P08LogY * q11EdgeS001G033082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G033082P08LogY) * q11EdgeS001G033082P08LogP6) / ((1 : Rat) - (q11EdgeS001G033082P08LogY ^ 2))))) + ((q11EdgeS001G033082P08LogK : Rat) * L2.lo))) = N3.frac (317807480422) 1099511627776 := root129_rdn_cert (317807480422 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (848333106666307882113124993942787386851147993918575605487181599477828716410108734552009406314476245645291075457090944007660499594485695823580220116434944000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((317807484020 : Int)-1) * 848333106666307882113124993942787386851147993918575605487181599477828716410108734552009406314476245645291075457090944007660499594485695823580220116434944000000000000000000000 < (245205783576340414261792362391786909871415353965009432154263377711003000342693825330627670734875469556182895771403395577836306570897098939222297464955404783798597396309611967 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 470351035676778314096235679037911881985110567016845879847917277090259011872609115864698538100026208852341355776249507386765247283865329189194644550213239762056829111099195391 rfl
  have hInt119 : (245205783576340414261792362391786909871415353965009432154263377711003000342693825330627670734875469556182895771403395577836306570897098939222297464955404783798597396309611967 : Int) * 1099511627776 ≤ (317807484020 : Int) * 848333106666307882113124993942787386851147993918575605487181599477828716410108734552009406314476245645291075457090944007660499594485695823580220116434944000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 377982070989529568016889314904875504866037426901729725639264322387569704537499618687310868214450036792949719680841436620895252310620366634385575566221704237943170888900804608 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G033082P08LogY * q11EdgeS001G033082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G033082P08LogY) * q11EdgeS001G033082P08LogP6) / ((1 : Rat) - (q11EdgeS001G033082P08LogY ^ 2))))) + ((q11EdgeS001G033082P08LogUp - q11EdgeS001G033082P08LogDown) / q11EdgeS001G033082P08LogDown)) + ((q11EdgeS001G033082P08LogK : Rat) * L2.hi))) = N3.frac (317807484020) 1099511627776 := root129_rup_cert (317807484020 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G033082P08LogPositive.lo = N3.frac (158903740211) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G033082P08LogPositive.hi = N3.frac (79451871005) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (317807480422 : Int) * 549755813888 = (158903740211 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G033082P08LogY * q11EdgeS001G033082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G033082P08LogY) * q11EdgeS001G033082P08LogP6) / ((1 : Rat) - (q11EdgeS001G033082P08LogY ^ 2))))) + ((q11EdgeS001G033082P08LogK : Rat) * L2.lo))) = q11EdgeS001G033082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (317807484020 : Int) * 274877906944 = (79451871005 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G033082P08LogY * q11EdgeS001G033082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G033082P08LogY) * q11EdgeS001G033082P08LogP6) / ((1 : Rat) - (q11EdgeS001G033082P08LogY ^ 2))))) + ((q11EdgeS001G033082P08LogUp - q11EdgeS001G033082P08LogDown) / q11EdgeS001G033082P08LogDown)) + ((q11EdgeS001G033082P08LogK : Rat) * L2.hi))) = q11EdgeS001G033082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G033082P08LogValue : QI := ⟨((158903740211 : Rat) / 549755813888), ((79451871005 : Rat) / 274877906944)⟩
theorem q11EdgeS001G033082P08LogValue_exact : logI q11EdgeS001G033082P08LogArgument = q11EdgeS001G033082P08LogValue := by
  refine q11LogI082_exact q11EdgeS001G033082P08LogArgument q11EdgeS001G033082P08LogK q11EdgeS001G033082P08LogPositive q11EdgeS001G033082P08LogValue q11EdgeS001G033082P08LogK_exact q11EdgeS001G033082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082P08LogArgument = N3.frac (33591713844784779319256020672956259032862241) (25159491064179920738934272409712206025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25159491064179920738934272409712206025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25159491064179920738934272409712206024999999 rfl
  have hInt7 : (0 : Int) * 25159491064179920738934272409712206025000000 < (33591713844784779319256020672956259032862241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33591713844784779319256020672956259032862240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G033082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G033082P08LogPositive.lo = N3.frac (158903740211) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G033082P08LogPositive.hi = N3.frac (79451871005) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G033082P08LogValue.lo = N3.frac (158903740211) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G033082P08LogValue.hi = N3.frac (79451871005) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (158903740211 : Int) * 549755813888 = (158903740211 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G033082P08LogPositive.lo = q11EdgeS001G033082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (79451871005 : Int) * 274877906944 = (79451871005 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G033082P08LogPositive.hi = q11EdgeS001G033082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G033082P08AtanMagnitude : Rat := ((5759703565478086132079 : Rat) / 646164594050000000000)
def q11EdgeS001G033082P08AtanReduced : Rat := ((646164594050000000000 : Rat) / 5759703565478086132079)
def q11EdgeS001G033082P08AtanRatio : Rat := ((646164594050000000000 : Rat) / 5759703565478086132079)
def q11EdgeS001G033082P08AtanDown : Rat := ((963680081 : Rat) / 8589934592)
def q11EdgeS001G033082P08AtanUp : Rat := ((123351050369 : Rat) / 1099511627776)
def q11EdgeS001G033082P08AtanIndex : Nat := 0
theorem q11EdgeS001G033082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G033082P08AtanArgument = q11EdgeS001G033082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS001G033082P08AtanArgument = N3.frac (5759703565478086132079) (646164594050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (646164594050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 646164594049999999999 rfl
  have hInt5 : (0 : Int) * 646164594050000000000 ≤ (5759703565478086132079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5759703565478086132079 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G033082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G033082P08AtanMagnitude = N3.frac (5759703565478086132079) (646164594050000000000) := rfl
  have hInt8 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5759703565478086132079 : Int) * 646164594050000000000 = (5759703565478086132079 : Int) * 646164594050000000000 := rfl
  have hBridge11 : q11EdgeS001G033082P08AtanArgument = q11EdgeS001G033082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G033082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS001G033082P08AtanMagnitude = q11EdgeS001G033082P08AtanReduced := by
  have hBridge1 : q11EdgeS001G033082P08AtanMagnitude = N3.frac (5759703565478086132079) (646164594050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (646164594050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 646164594049999999999 rfl
  have hInt5 : (1 : Int) * 646164594050000000000 < (5759703565478086132079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5113538971428086132078 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G033082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5759703565478086132079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5759703565478086132079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 646164594050000000000 * (5759703565478086132079 : Int) = (646164594050000000000 : Int) * 1 * (5759703565478086132079 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G033082P08AtanMagnitude) = N3.frac (646164594050000000000) (5759703565478086132079) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G033082P08AtanReduced = N3.frac (646164594050000000000) (5759703565478086132079) := rfl
  have hInt14 : (5759703565478086132079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5759703565478086132079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (646164594050000000000 : Int) * 5759703565478086132079 = (646164594050000000000 : Int) * 5759703565478086132079 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G033082P08AtanMagnitude) = q11EdgeS001G033082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G033082P08AtanIndex_exact : atIdx q11EdgeS001G033082P08AtanReduced = q11EdgeS001G033082P08AtanIndex := by
  have hBridge1 : q11EdgeS001G033082P08AtanReduced = N3.frac (646164594050000000000) (5759703565478086132079) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5759703565478086132079 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5759703565478086132078 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (646164594050000000000 : Int) * 8 < (1 : Int) * 5759703565478086132079 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 590386813078086132078 rfl
  have hBridge13 : q11EdgeS001G033082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G033082P08AtanIndex]
theorem q11EdgeS001G033082P08AtanRatio_exact : (q11EdgeS001G033082P08AtanReduced - (q11EdgeS001G033082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS001G033082P08AtanReduced * ((q11EdgeS001G033082P08AtanIndex : Rat) / 4)) = q11EdgeS001G033082P08AtanRatio := by
  have hBridge1 : q11EdgeS001G033082P08AtanReduced = N3.frac (646164594050000000000) (5759703565478086132079) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G033082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G033082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G033082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G033082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5759703565478086132079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5759703565478086132079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((646164594050000000000 : Int) * 1 - (0 : Int) * 5759703565478086132079) * (5759703565478086132079 : Int) = (646164594050000000000 : Int) * 5759703565478086132079 * 1 := rfl
  have hBridge16 : (q11EdgeS001G033082P08AtanReduced - ((q11EdgeS001G033082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (646164594050000000000) (5759703565478086132079) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5759703565478086132079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (646164594050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5759703565478086132079 * 1 := rfl
  have hBridge22 : (q11EdgeS001G033082P08AtanReduced * ((q11EdgeS001G033082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G033082P08AtanReduced * ((q11EdgeS001G033082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5759703565478086132079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5759703565478086132079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (646164594050000000000 : Int) * 1 * (5759703565478086132079 : Int) = (646164594050000000000 : Int) * 5759703565478086132079 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G033082P08AtanReduced - ((q11EdgeS001G033082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G033082P08AtanReduced * ((q11EdgeS001G033082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (646164594050000000000) (5759703565478086132079) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G033082P08AtanRatio = N3.frac (646164594050000000000) (5759703565478086132079) := rfl
  have hInt35 : (5759703565478086132079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5759703565478086132079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (646164594050000000000 : Int) * 5759703565478086132079 = (646164594050000000000 : Int) * 5759703565478086132079 := rfl
  have hBridge38 : ((q11EdgeS001G033082P08AtanReduced - ((q11EdgeS001G033082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G033082P08AtanReduced * ((q11EdgeS001G033082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G033082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G033082P08AtanDown_exact : rdn q11EdgeS001G033082P08AtanRatio = q11EdgeS001G033082P08AtanDown := by
  have hBridge1 : q11EdgeS001G033082P08AtanRatio = N3.frac (646164594050000000000) (5759703565478086132079) := rfl
  have hInt2 : 0 < (5759703565478086132079 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (123351050368 : Int) * 5759703565478086132079 ≤ (646164594050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5097155854480970444928 rfl
  have hInt4 : (646164594050000000000 : Int) * 1099511627776 < ((123351050368 : Int)+1) * 5759703565478086132079 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 662547710997115687150 rfl
  have hBridge5 : (rdn q11EdgeS001G033082P08AtanRatio) = N3.frac (123351050368) 1099511627776 := root129_rdn_cert (123351050368 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G033082P08AtanDown = N3.frac (963680081) (8589934592) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (123351050368 : Int) * 8589934592 = (963680081 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G033082P08AtanRatio) = q11EdgeS001G033082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G033082P08AtanUp_exact : rup q11EdgeS001G033082P08AtanRatio = q11EdgeS001G033082P08AtanUp := by
  have hBridge1 : q11EdgeS001G033082P08AtanRatio = N3.frac (646164594050000000000) (5759703565478086132079) := rfl
  have hInt2 : 0 < (5759703565478086132079 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((123351050369 : Int)-1) * 5759703565478086132079 < (646164594050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5097155854480970444927 rfl
  have hInt4 : (646164594050000000000 : Int) * 1099511627776 ≤ (123351050369 : Int) * 5759703565478086132079 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 662547710997115687151 rfl
  have hBridge5 : (rup q11EdgeS001G033082P08AtanRatio) = N3.frac (123351050369) 1099511627776 := root129_rup_cert (123351050369 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G033082P08AtanUp = N3.frac (123351050369) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (123351050369 : Int) * 1099511627776 = (123351050369 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G033082P08AtanRatio) = q11EdgeS001G033082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G033082P08AtanH0 : Rat := ((1078180880146032769716403662617289775396875975800973087158152982443928201317908502418472729227125089331 : Rat) / (495 * 2 ^ 330))
def q11EdgeS001G033082P08AtanH1 : Rat := ((4854451508460811309397208538928081433774514989961290405325907175933584442382734509 : Rat) / (495 * 2 ^ 264))
def q11EdgeS001G033082P08AtanH2 : Rat := ((39417634248888705798872202807466018636268644756117222573088371 : Rat) / (495 * 2 ^ 198))
def q11EdgeS001G033082P08AtanH3 : Rat := ((533785221574200361872742598872973929176319 : Rat) / (693 * 2 ^ 132))
def q11EdgeS001G033082P08AtanH4 : Rat := ((803298625556574772055 : Rat) / (99 * 2 ^ 66))
def q11EdgeS001G033082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G033082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G033082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G033082P08AtanP1 : Rat := ((928679298516166561 : Rat) / (1 * 2 ^ 66))
def q11EdgeS001G033082P08AtanP2 : Rat := ((862445239492479203307536274694566721 : Rat) / (1 * 2 ^ 132))
def q11EdgeS001G033082P08AtanP3 : Rat := ((800935040020482856126896441428156211164287687763616481 : Rat) / (1 * 2 ^ 198))
def q11EdgeS001G033082P08AtanP4 : Rat := ((743811791123239809640731191550676143393499772629818725323898037920691841 : Rat) / (1 * 2 ^ 264))
def q11EdgeS001G033082P08AtanP5 : Rat := ((690762612408383752158140894896536316940167468769185315093667909983605539922378716309728801 : Rat) / (1 * 2 ^ 330))
def q11EdgeS001G033082P08AtanP6 : Rat := ((641496938332612474383039640177351043319707834425616227571761605752301942296320878674942522420249024054823361 : Rat) / (1 * 2 ^ 396))
theorem q11EdgeS001G033082P08AtanH6_exact : hsum (-q11EdgeS001G033082P08AtanDown ^ 2) 6 0 = q11EdgeS001G033082P08AtanH6 := by
  have hBridge1 : q11EdgeS001G033082P08AtanDown = N3.frac (963680081) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (963680081 : Int) * (963680081 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (928679298516166561 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS001G033082P08AtanDown * q11EdgeS001G033082P08AtanDown) = N3.frac (928679298516166561) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P08AtanDown ^ 2) = (q11EdgeS001G033082P08AtanDown * q11EdgeS001G033082P08AtanDown) := pow_two q11EdgeS001G033082P08AtanDown
  have hBridge8 : (q11EdgeS001G033082P08AtanDown ^ 2) = N3.frac (928679298516166561) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082P08AtanDown ^ 2)) = N3.frac (-928679298516166561) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (928679298516166561) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G033082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G033082P08AtanH5_exact : hsum (-q11EdgeS001G033082P08AtanDown ^ 2) 5 1 = q11EdgeS001G033082P08AtanH5 := by
  have hBridge1 : q11EdgeS001G033082P08AtanDown = N3.frac (963680081) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (963680081 : Int) * (963680081 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (928679298516166561 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS001G033082P08AtanDown * q11EdgeS001G033082P08AtanDown) = N3.frac (928679298516166561) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P08AtanDown ^ 2) = (q11EdgeS001G033082P08AtanDown * q11EdgeS001G033082P08AtanDown) := pow_two q11EdgeS001G033082P08AtanDown
  have hBridge8 : (q11EdgeS001G033082P08AtanDown ^ 2) = N3.frac (928679298516166561) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082P08AtanDown ^ 2)) = N3.frac (-928679298516166561) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (928679298516166561) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-928679298516166561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G033082P08AtanDown ^ 2)) * q11EdgeS001G033082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G033082P08AtanDown ^ 2)) * q11EdgeS001G033082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G033082P08AtanDown ^ 2)) * q11EdgeS001G033082P08AtanH6)) = q11EdgeS001G033082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082P08AtanDown ^ 2) 5 0 q11EdgeS001G033082P08AtanH6 q11EdgeS001G033082P08AtanH5 q11EdgeS001G033082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_81342375330591e7 : q11EdgeS001G033082P08AtanH4 = N3.frac (803298625556574772055) (((99 * 2 ^ 66 : Nat) : Int)) := by simp only [q11EdgeS001G033082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P08AtanH4_exact : hsum (-q11EdgeS001G033082P08AtanDown ^ 2) 4 2 = q11EdgeS001G033082P08AtanH4 := by
  have hBridge1 : q11EdgeS001G033082P08AtanDown = N3.frac (963680081) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (963680081 : Int) * (963680081 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (928679298516166561 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS001G033082P08AtanDown * q11EdgeS001G033082P08AtanDown) = N3.frac (928679298516166561) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P08AtanDown ^ 2) = (q11EdgeS001G033082P08AtanDown * q11EdgeS001G033082P08AtanDown) := pow_two q11EdgeS001G033082P08AtanDown
  have hBridge8 : (q11EdgeS001G033082P08AtanDown ^ 2) = N3.frac (928679298516166561) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082P08AtanDown ^ 2)) = N3.frac (-928679298516166561) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (928679298516166561) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082P08AtanH4 = N3.frac (803298625556574772055) (((99 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_81342375330591e7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-928679298516166561 : Int) * (1 : Int) * (((11 * 2 ^ 66 : Nat) : Int) : Int) = (-928679298516166561 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G033082P08AtanDown ^ 2)) * q11EdgeS001G033082P08AtanH5) = N3.frac (-928679298516166561) (((11 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 66 : Nat) : Int) + (-928679298516166561 : Int) * 9) * (((99 * 2 ^ 66 : Nat) : Int) : Int) = (803298625556574772055 : Int) * 9 * ((11 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G033082P08AtanDown ^ 2)) * q11EdgeS001G033082P08AtanH5)) = N3.frac (803298625556574772055) (((99 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (803298625556574772055 : Int) * ((99 * 2 ^ 66 : Nat) : Int) = (803298625556574772055 : Int) * ((99 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G033082P08AtanDown ^ 2)) * q11EdgeS001G033082P08AtanH5)) = q11EdgeS001G033082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082P08AtanDown ^ 2) 4 1 q11EdgeS001G033082P08AtanH5 q11EdgeS001G033082P08AtanH4 q11EdgeS001G033082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_eb3fb7ffdcc20881 : q11EdgeS001G033082P08AtanH3 = N3.frac (533785221574200361872742598872973929176319) (((693 * 2 ^ 132 : Nat) : Int)) := by simp only [q11EdgeS001G033082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P08AtanH3_exact : hsum (-q11EdgeS001G033082P08AtanDown ^ 2) 3 3 = q11EdgeS001G033082P08AtanH3 := by
  have hBridge1 : q11EdgeS001G033082P08AtanDown = N3.frac (963680081) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (963680081 : Int) * (963680081 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (928679298516166561 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS001G033082P08AtanDown * q11EdgeS001G033082P08AtanDown) = N3.frac (928679298516166561) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P08AtanDown ^ 2) = (q11EdgeS001G033082P08AtanDown * q11EdgeS001G033082P08AtanDown) := pow_two q11EdgeS001G033082P08AtanDown
  have hBridge8 : (q11EdgeS001G033082P08AtanDown ^ 2) = N3.frac (928679298516166561) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082P08AtanDown ^ 2)) = N3.frac (-928679298516166561) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (928679298516166561) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082P08AtanH3 = N3.frac (533785221574200361872742598872973929176319) (((693 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_eb3fb7ffdcc20881
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082P08AtanH4 = N3.frac (803298625556574772055) (((99 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_81342375330591e7
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-928679298516166561 : Int) * (803298625556574772055 : Int) * (((99 * 2 ^ 132 : Nat) : Int) : Int) = (-746006804080880607606111328420988252855 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((99 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082P08AtanDown ^ 2)) * q11EdgeS001G033082P08AtanH4) = N3.frac (-746006804080880607606111328420988252855) (((99 * 2 ^ 132 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 132 : Nat) : Int) + (-746006804080880607606111328420988252855 : Int) * 7) * (((693 * 2 ^ 132 : Nat) : Int) : Int) = (533785221574200361872742598872973929176319 : Int) * 7 * ((99 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G033082P08AtanDown ^ 2)) * q11EdgeS001G033082P08AtanH4)) = N3.frac (533785221574200361872742598872973929176319) (((693 * 2 ^ 132 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (533785221574200361872742598872973929176319 : Int) * ((693 * 2 ^ 132 : Nat) : Int) = (533785221574200361872742598872973929176319 : Int) * ((693 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G033082P08AtanDown ^ 2)) * q11EdgeS001G033082P08AtanH4)) = q11EdgeS001G033082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082P08AtanDown ^ 2) 3 2 q11EdgeS001G033082P08AtanH4 q11EdgeS001G033082P08AtanH3 q11EdgeS001G033082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b5f85ad71022a452 : q11EdgeS001G033082P08AtanH2 = N3.frac (39417634248888705798872202807466018636268644756117222573088371) (((495 * 2 ^ 198 : Nat) : Int)) := by simp only [q11EdgeS001G033082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P08AtanH2_exact : hsum (-q11EdgeS001G033082P08AtanDown ^ 2) 2 4 = q11EdgeS001G033082P08AtanH2 := by
  have hBridge1 : q11EdgeS001G033082P08AtanDown = N3.frac (963680081) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (963680081 : Int) * (963680081 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (928679298516166561 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS001G033082P08AtanDown * q11EdgeS001G033082P08AtanDown) = N3.frac (928679298516166561) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P08AtanDown ^ 2) = (q11EdgeS001G033082P08AtanDown * q11EdgeS001G033082P08AtanDown) := pow_two q11EdgeS001G033082P08AtanDown
  have hBridge8 : (q11EdgeS001G033082P08AtanDown ^ 2) = N3.frac (928679298516166561) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082P08AtanDown ^ 2)) = N3.frac (-928679298516166561) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (928679298516166561) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082P08AtanH2 = N3.frac (39417634248888705798872202807466018636268644756117222573088371) (((495 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_b5f85ad71022a452
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082P08AtanH3 = N3.frac (533785221574200361872742598872973929176319) (((693 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_eb3fb7ffdcc20881
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-928679298516166561 : Int) * (533785221574200361872742598872973929176319 : Int) * (((99 * 2 ^ 198 : Nat) : Int) : Int) = (-70816469304260704158271795595551155231175868001380020124137 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((693 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082P08AtanDown ^ 2)) * q11EdgeS001G033082P08AtanH3) = N3.frac (-70816469304260704158271795595551155231175868001380020124137) (((99 * 2 ^ 198 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 198 : Nat) : Int) + (-70816469304260704158271795595551155231175868001380020124137 : Int) * 5) * (((495 * 2 ^ 198 : Nat) : Int) : Int) = (39417634248888705798872202807466018636268644756117222573088371 : Int) * 5 * ((99 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G033082P08AtanDown ^ 2)) * q11EdgeS001G033082P08AtanH3)) = N3.frac (39417634248888705798872202807466018636268644756117222573088371) (((495 * 2 ^ 198 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (39417634248888705798872202807466018636268644756117222573088371 : Int) * ((495 * 2 ^ 198 : Nat) : Int) = (39417634248888705798872202807466018636268644756117222573088371 : Int) * ((495 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G033082P08AtanDown ^ 2)) * q11EdgeS001G033082P08AtanH3)) = q11EdgeS001G033082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082P08AtanDown ^ 2) 2 3 q11EdgeS001G033082P08AtanH3 q11EdgeS001G033082P08AtanH2 q11EdgeS001G033082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d49d11eacf37250a : q11EdgeS001G033082P08AtanH1 = N3.frac (4854451508460811309397208538928081433774514989961290405325907175933584442382734509) (((495 * 2 ^ 264 : Nat) : Int)) := by simp only [q11EdgeS001G033082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P08AtanH1_exact : hsum (-q11EdgeS001G033082P08AtanDown ^ 2) 1 5 = q11EdgeS001G033082P08AtanH1 := by
  have hBridge1 : q11EdgeS001G033082P08AtanDown = N3.frac (963680081) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (963680081 : Int) * (963680081 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (928679298516166561 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS001G033082P08AtanDown * q11EdgeS001G033082P08AtanDown) = N3.frac (928679298516166561) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P08AtanDown ^ 2) = (q11EdgeS001G033082P08AtanDown * q11EdgeS001G033082P08AtanDown) := pow_two q11EdgeS001G033082P08AtanDown
  have hBridge8 : (q11EdgeS001G033082P08AtanDown ^ 2) = N3.frac (928679298516166561) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082P08AtanDown ^ 2)) = N3.frac (-928679298516166561) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (928679298516166561) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082P08AtanH1 = N3.frac (4854451508460811309397208538928081433774514989961290405325907175933584442382734509) (((495 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_d49d11eacf37250a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082P08AtanH2 = N3.frac (39417634248888705798872202807466018636268644756117222573088371) (((495 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_b5f85ad71022a452
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-928679298516166561 : Int) * (39417634248888705798872202807466018636268644756117222573088371 : Int) * (((495 * 2 ^ 264 : Nat) : Int) : Int) = (-36606340923424785294429867838895793947609162315367019700781172560666153608162131 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((495 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082P08AtanDown ^ 2)) * q11EdgeS001G033082P08AtanH2) = N3.frac (-36606340923424785294429867838895793947609162315367019700781172560666153608162131) (((495 * 2 ^ 264 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 264 : Nat) : Int) + (-36606340923424785294429867838895793947609162315367019700781172560666153608162131 : Int) * 3) * (((495 * 2 ^ 264 : Nat) : Int) : Int) = (4854451508460811309397208538928081433774514989961290405325907175933584442382734509 : Int) * 3 * ((495 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G033082P08AtanDown ^ 2)) * q11EdgeS001G033082P08AtanH2)) = N3.frac (4854451508460811309397208538928081433774514989961290405325907175933584442382734509) (((495 * 2 ^ 264 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (4854451508460811309397208538928081433774514989961290405325907175933584442382734509 : Int) * ((495 * 2 ^ 264 : Nat) : Int) = (4854451508460811309397208538928081433774514989961290405325907175933584442382734509 : Int) * ((495 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G033082P08AtanDown ^ 2)) * q11EdgeS001G033082P08AtanH2)) = q11EdgeS001G033082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082P08AtanDown ^ 2) 1 4 q11EdgeS001G033082P08AtanH2 q11EdgeS001G033082P08AtanH1 q11EdgeS001G033082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c0eec43a8afe38d6 : q11EdgeS001G033082P08AtanH0 = N3.frac (1078180880146032769716403662617289775396875975800973087158152982443928201317908502418472729227125089331) (((495 * 2 ^ 330 : Nat) : Int)) := by simp only [q11EdgeS001G033082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P08AtanH0_exact : hsum (-q11EdgeS001G033082P08AtanDown ^ 2) 0 6 = q11EdgeS001G033082P08AtanH0 := by
  have hBridge1 : q11EdgeS001G033082P08AtanDown = N3.frac (963680081) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (963680081 : Int) * (963680081 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (928679298516166561 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS001G033082P08AtanDown * q11EdgeS001G033082P08AtanDown) = N3.frac (928679298516166561) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P08AtanDown ^ 2) = (q11EdgeS001G033082P08AtanDown * q11EdgeS001G033082P08AtanDown) := pow_two q11EdgeS001G033082P08AtanDown
  have hBridge8 : (q11EdgeS001G033082P08AtanDown ^ 2) = N3.frac (928679298516166561) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082P08AtanDown ^ 2)) = N3.frac (-928679298516166561) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (928679298516166561) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082P08AtanH0 = N3.frac (1078180880146032769716403662617289775396875975800973087158152982443928201317908502418472729227125089331) (((495 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_c0eec43a8afe38d6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082P08AtanH1 = N3.frac (4854451508460811309397208538928081433774514989961290405325907175933584442382734509) (((495 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_d49d11eacf37250a
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-928679298516166561 : Int) * (4854451508460811309397208538928081433774514989961290405325907175933584442382734509 : Int) * (((495 * 2 ^ 330 : Nat) : Int) : Int) = (-4508228621558132847984939805932800452942892491167068872603467728998533285782579577166293399286553549 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((495 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082P08AtanDown ^ 2)) * q11EdgeS001G033082P08AtanH1) = N3.frac (-4508228621558132847984939805932800452942892491167068872603467728998533285782579577166293399286553549) (((495 * 2 ^ 330 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 330 : Nat) : Int) + (-4508228621558132847984939805932800452942892491167068872603467728998533285782579577166293399286553549 : Int) * 1) * (((495 * 2 ^ 330 : Nat) : Int) : Int) = (1078180880146032769716403662617289775396875975800973087158152982443928201317908502418472729227125089331 : Int) * 1 * ((495 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G033082P08AtanDown ^ 2)) * q11EdgeS001G033082P08AtanH1)) = N3.frac (1078180880146032769716403662617289775396875975800973087158152982443928201317908502418472729227125089331) (((495 * 2 ^ 330 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1078180880146032769716403662617289775396875975800973087158152982443928201317908502418472729227125089331 : Int) * ((495 * 2 ^ 330 : Nat) : Int) = (1078180880146032769716403662617289775396875975800973087158152982443928201317908502418472729227125089331 : Int) * ((495 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G033082P08AtanDown ^ 2)) * q11EdgeS001G033082P08AtanH1)) = q11EdgeS001G033082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082P08AtanDown ^ 2) 0 5 q11EdgeS001G033082P08AtanH1 q11EdgeS001G033082P08AtanH0 q11EdgeS001G033082P08AtanH1_exact hBridge33
theorem q11EdgeS001G033082P08AtanP0_exact : (q11EdgeS001G033082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G033082P08AtanP0 := by
  have hBridge1 : q11EdgeS001G033082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G033082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_19c8537892013617 : q11EdgeS001G033082P08AtanP1 = N3.frac (928679298516166561) (((1 * 2 ^ 66 : Nat) : Int)) := by simp only [q11EdgeS001G033082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P08AtanP1_exact : (q11EdgeS001G033082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G033082P08AtanP1 := by
  have hBridge1 : q11EdgeS001G033082P08AtanP1 = N3.frac (928679298516166561) (((1 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_19c8537892013617
  have hBridge2 : q11EdgeS001G033082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G033082P08AtanDown = N3.frac (963680081) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (963680081 : Int) * (963680081 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (928679298516166561 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS001G033082P08AtanDown * q11EdgeS001G033082P08AtanDown) = N3.frac (928679298516166561) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P08AtanDown ^ 2) = (q11EdgeS001G033082P08AtanDown * q11EdgeS001G033082P08AtanDown) := pow_two q11EdgeS001G033082P08AtanDown
  have hBridge10 : (q11EdgeS001G033082P08AtanDown ^ 2) = N3.frac (928679298516166561) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (928679298516166561 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (928679298516166561 : Int) * 1 * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P08AtanP0 * (q11EdgeS001G033082P08AtanDown ^ 2)) = N3.frac (928679298516166561) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (928679298516166561 : Int) * ((1 * 2 ^ 66 : Nat) : Int) = (928679298516166561 : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082P08AtanP0 * (q11EdgeS001G033082P08AtanDown ^ 2)) = q11EdgeS001G033082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P08AtanDown ^ 2) 0 q11EdgeS001G033082P08AtanP0 q11EdgeS001G033082P08AtanP1 q11EdgeS001G033082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_994369d63a1b6cbe : q11EdgeS001G033082P08AtanP2 = N3.frac (862445239492479203307536274694566721) (((1 * 2 ^ 132 : Nat) : Int)) := by simp only [q11EdgeS001G033082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P08AtanP2_exact : (q11EdgeS001G033082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G033082P08AtanP2 := by
  have hBridge1 : q11EdgeS001G033082P08AtanP2 = N3.frac (862445239492479203307536274694566721) (((1 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_994369d63a1b6cbe
  have hBridge2 : q11EdgeS001G033082P08AtanP1 = N3.frac (928679298516166561) (((1 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_19c8537892013617
  have hBridge3 : q11EdgeS001G033082P08AtanDown = N3.frac (963680081) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (963680081 : Int) * (963680081 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (928679298516166561 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS001G033082P08AtanDown * q11EdgeS001G033082P08AtanDown) = N3.frac (928679298516166561) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P08AtanDown ^ 2) = (q11EdgeS001G033082P08AtanDown * q11EdgeS001G033082P08AtanDown) := pow_two q11EdgeS001G033082P08AtanDown
  have hBridge10 : (q11EdgeS001G033082P08AtanDown ^ 2) = N3.frac (928679298516166561) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (928679298516166561 : Int) * (928679298516166561 : Int) * (((1 * 2 ^ 132 : Nat) : Int) : Int) = (862445239492479203307536274694566721 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P08AtanP1 * (q11EdgeS001G033082P08AtanDown ^ 2)) = N3.frac (862445239492479203307536274694566721) (((1 * 2 ^ 132 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (862445239492479203307536274694566721 : Int) * ((1 * 2 ^ 132 : Nat) : Int) = (862445239492479203307536274694566721 : Int) * ((1 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082P08AtanP1 * (q11EdgeS001G033082P08AtanDown ^ 2)) = q11EdgeS001G033082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P08AtanDown ^ 2) 1 q11EdgeS001G033082P08AtanP1 q11EdgeS001G033082P08AtanP2 q11EdgeS001G033082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d69962c5cd36cef2 : q11EdgeS001G033082P08AtanP3 = N3.frac (800935040020482856126896441428156211164287687763616481) (((1 * 2 ^ 198 : Nat) : Int)) := by simp only [q11EdgeS001G033082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P08AtanP3_exact : (q11EdgeS001G033082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G033082P08AtanP3 := by
  have hBridge1 : q11EdgeS001G033082P08AtanP3 = N3.frac (800935040020482856126896441428156211164287687763616481) (((1 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_d69962c5cd36cef2
  have hBridge2 : q11EdgeS001G033082P08AtanP2 = N3.frac (862445239492479203307536274694566721) (((1 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_994369d63a1b6cbe
  have hBridge3 : q11EdgeS001G033082P08AtanDown = N3.frac (963680081) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (963680081 : Int) * (963680081 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (928679298516166561 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS001G033082P08AtanDown * q11EdgeS001G033082P08AtanDown) = N3.frac (928679298516166561) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P08AtanDown ^ 2) = (q11EdgeS001G033082P08AtanDown * q11EdgeS001G033082P08AtanDown) := pow_two q11EdgeS001G033082P08AtanDown
  have hBridge10 : (q11EdgeS001G033082P08AtanDown ^ 2) = N3.frac (928679298516166561) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (862445239492479203307536274694566721 : Int) * (928679298516166561 : Int) * (((1 * 2 ^ 198 : Nat) : Int) : Int) = (800935040020482856126896441428156211164287687763616481 : Int) * ((1 * 2 ^ 132 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P08AtanP2 * (q11EdgeS001G033082P08AtanDown ^ 2)) = N3.frac (800935040020482856126896441428156211164287687763616481) (((1 * 2 ^ 198 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (800935040020482856126896441428156211164287687763616481 : Int) * ((1 * 2 ^ 198 : Nat) : Int) = (800935040020482856126896441428156211164287687763616481 : Int) * ((1 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082P08AtanP2 * (q11EdgeS001G033082P08AtanDown ^ 2)) = q11EdgeS001G033082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P08AtanDown ^ 2) 2 q11EdgeS001G033082P08AtanP2 q11EdgeS001G033082P08AtanP3 q11EdgeS001G033082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5017d29504802f7d : q11EdgeS001G033082P08AtanP4 = N3.frac (743811791123239809640731191550676143393499772629818725323898037920691841) (((1 * 2 ^ 264 : Nat) : Int)) := by simp only [q11EdgeS001G033082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P08AtanP4_exact : (q11EdgeS001G033082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G033082P08AtanP4 := by
  have hBridge1 : q11EdgeS001G033082P08AtanP4 = N3.frac (743811791123239809640731191550676143393499772629818725323898037920691841) (((1 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_5017d29504802f7d
  have hBridge2 : q11EdgeS001G033082P08AtanP3 = N3.frac (800935040020482856126896441428156211164287687763616481) (((1 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_d69962c5cd36cef2
  have hBridge3 : q11EdgeS001G033082P08AtanDown = N3.frac (963680081) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (963680081 : Int) * (963680081 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (928679298516166561 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS001G033082P08AtanDown * q11EdgeS001G033082P08AtanDown) = N3.frac (928679298516166561) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P08AtanDown ^ 2) = (q11EdgeS001G033082P08AtanDown * q11EdgeS001G033082P08AtanDown) := pow_two q11EdgeS001G033082P08AtanDown
  have hBridge10 : (q11EdgeS001G033082P08AtanDown ^ 2) = N3.frac (928679298516166561) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (800935040020482856126896441428156211164287687763616481 : Int) * (928679298516166561 : Int) * (((1 * 2 ^ 264 : Nat) : Int) : Int) = (743811791123239809640731191550676143393499772629818725323898037920691841 : Int) * ((1 * 2 ^ 198 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P08AtanP3 * (q11EdgeS001G033082P08AtanDown ^ 2)) = N3.frac (743811791123239809640731191550676143393499772629818725323898037920691841) (((1 * 2 ^ 264 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (743811791123239809640731191550676143393499772629818725323898037920691841 : Int) * ((1 * 2 ^ 264 : Nat) : Int) = (743811791123239809640731191550676143393499772629818725323898037920691841 : Int) * ((1 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082P08AtanP3 * (q11EdgeS001G033082P08AtanDown ^ 2)) = q11EdgeS001G033082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P08AtanDown ^ 2) 3 q11EdgeS001G033082P08AtanP3 q11EdgeS001G033082P08AtanP4 q11EdgeS001G033082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c438b5530c534bda : q11EdgeS001G033082P08AtanP5 = N3.frac (690762612408383752158140894896536316940167468769185315093667909983605539922378716309728801) (((1 * 2 ^ 330 : Nat) : Int)) := by simp only [q11EdgeS001G033082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P08AtanP5_exact : (q11EdgeS001G033082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G033082P08AtanP5 := by
  have hBridge1 : q11EdgeS001G033082P08AtanP5 = N3.frac (690762612408383752158140894896536316940167468769185315093667909983605539922378716309728801) (((1 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_c438b5530c534bda
  have hBridge2 : q11EdgeS001G033082P08AtanP4 = N3.frac (743811791123239809640731191550676143393499772629818725323898037920691841) (((1 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_5017d29504802f7d
  have hBridge3 : q11EdgeS001G033082P08AtanDown = N3.frac (963680081) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (963680081 : Int) * (963680081 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (928679298516166561 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS001G033082P08AtanDown * q11EdgeS001G033082P08AtanDown) = N3.frac (928679298516166561) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P08AtanDown ^ 2) = (q11EdgeS001G033082P08AtanDown * q11EdgeS001G033082P08AtanDown) := pow_two q11EdgeS001G033082P08AtanDown
  have hBridge10 : (q11EdgeS001G033082P08AtanDown ^ 2) = N3.frac (928679298516166561) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (743811791123239809640731191550676143393499772629818725323898037920691841 : Int) * (928679298516166561 : Int) * (((1 * 2 ^ 330 : Nat) : Int) : Int) = (690762612408383752158140894896536316940167468769185315093667909983605539922378716309728801 : Int) * ((1 * 2 ^ 264 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P08AtanP4 * (q11EdgeS001G033082P08AtanDown ^ 2)) = N3.frac (690762612408383752158140894896536316940167468769185315093667909983605539922378716309728801) (((1 * 2 ^ 330 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (690762612408383752158140894896536316940167468769185315093667909983605539922378716309728801 : Int) * ((1 * 2 ^ 330 : Nat) : Int) = (690762612408383752158140894896536316940167468769185315093667909983605539922378716309728801 : Int) * ((1 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082P08AtanP4 * (q11EdgeS001G033082P08AtanDown ^ 2)) = q11EdgeS001G033082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P08AtanDown ^ 2) 4 q11EdgeS001G033082P08AtanP4 q11EdgeS001G033082P08AtanP5 q11EdgeS001G033082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3024bea0aea8212c : q11EdgeS001G033082P08AtanP6 = N3.frac (641496938332612474383039640177351043319707834425616227571761605752301942296320878674942522420249024054823361) (((1 * 2 ^ 396 : Nat) : Int)) := by simp only [q11EdgeS001G033082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P08AtanP6_exact : (q11EdgeS001G033082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G033082P08AtanP6 := by
  have hBridge1 : q11EdgeS001G033082P08AtanP6 = N3.frac (641496938332612474383039640177351043319707834425616227571761605752301942296320878674942522420249024054823361) (((1 * 2 ^ 396 : Nat) : Int)) := root158SharedFracBridge_3024bea0aea8212c
  have hBridge2 : q11EdgeS001G033082P08AtanP5 = N3.frac (690762612408383752158140894896536316940167468769185315093667909983605539922378716309728801) (((1 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_c438b5530c534bda
  have hBridge3 : q11EdgeS001G033082P08AtanDown = N3.frac (963680081) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (963680081 : Int) * (963680081 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (928679298516166561 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS001G033082P08AtanDown * q11EdgeS001G033082P08AtanDown) = N3.frac (928679298516166561) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P08AtanDown ^ 2) = (q11EdgeS001G033082P08AtanDown * q11EdgeS001G033082P08AtanDown) := pow_two q11EdgeS001G033082P08AtanDown
  have hBridge10 : (q11EdgeS001G033082P08AtanDown ^ 2) = N3.frac (928679298516166561) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (690762612408383752158140894896536316940167468769185315093667909983605539922378716309728801 : Int) * (928679298516166561 : Int) * (((1 * 2 ^ 396 : Nat) : Int) : Int) = (641496938332612474383039640177351043319707834425616227571761605752301942296320878674942522420249024054823361 : Int) * ((1 * 2 ^ 330 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P08AtanP5 * (q11EdgeS001G033082P08AtanDown ^ 2)) = N3.frac (641496938332612474383039640177351043319707834425616227571761605752301942296320878674942522420249024054823361) (((1 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (641496938332612474383039640177351043319707834425616227571761605752301942296320878674942522420249024054823361 : Int) * ((1 * 2 ^ 396 : Nat) : Int) = (641496938332612474383039640177351043319707834425616227571761605752301942296320878674942522420249024054823361 : Int) * ((1 * 2 ^ 396 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082P08AtanP5 * (q11EdgeS001G033082P08AtanDown ^ 2)) = q11EdgeS001G033082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P08AtanDown ^ 2) 5 q11EdgeS001G033082P08AtanP5 q11EdgeS001G033082P08AtanP6 q11EdgeS001G033082P08AtanP5_exact hBridge19
def q11EdgeS001G033082P08AtanSeries : QI := ⟨((76666250209001690305522207576970950527435088600222886485671186523738006201261565583705510182324798292878492231237292455882392351589 : Rat) / (495 * 2 ^ 429)), ((76666250209672896225463764416486720329145794004642569005655963530520973088859327641002309850106509899959679063955816358150350818459 : Rat) / (495 * 2 ^ 429))⟩
def q11EdgeS001G033082P08AtanShifted : QI := ⟨((76666250209001690305522207576970950527435088600222886485671186523738006201261565583705510182324798292878492231237292455882392351589 : Rat) / (495 * 2 ^ 429)), ((76666250209672896225463764416486720329145794004642569005655963530520973088859327641002309850106509899959679063955816358150350818459 : Rat) / (495 * 2 ^ 429))⟩
def q11EdgeS001G033082P08AtanPositive : QI := ⟨((19097716218912167106970485984133846077130209057477420515148773182902739838782111347108916611250910324537259559353304087631616927148492654003909649 : Rat) / (9441375732421875 * 2 ^ 429)), ((19097716218924969343973292372721612308484712554740313211586367937838205458811012076065280165942056666158527930177591437907867386637070247237749743 : Rat) / (9441375732421875 * 2 ^ 429))⟩
def q11EdgeS001G033082P08AtanValue : QI := ⟨((1604271399463 : Rat) / 1099511627776), ((1604271399465 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_337f3004e18786bc : q11EdgeS001G033082P08AtanSeries.lo = N3.frac (76666250209001690305522207576970950527435088600222886485671186523738006201261565583705510182324798292878492231237292455882392351589) (((495 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS001G033082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_58f3a4756f0a847a : q11EdgeS001G033082P08AtanSeries.hi = N3.frac (76666250209672896225463764416486720329145794004642569005655963530520973088859327641002309850106509899959679063955816358150350818459) (((495 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS001G033082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P08AtanSeries_exact : atser q11EdgeS001G033082P08AtanRatio = q11EdgeS001G033082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G033082P08AtanRatio q11EdgeS001G033082P08AtanDown q11EdgeS001G033082P08AtanUp q11EdgeS001G033082P08AtanH0 q11EdgeS001G033082P08AtanP6 q11EdgeS001G033082P08AtanSeries
    q11EdgeS001G033082P08AtanDown_exact q11EdgeS001G033082P08AtanUp_exact q11EdgeS001G033082P08AtanH0_exact q11EdgeS001G033082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082P08AtanDown = N3.frac (963680081) (8589934592) := rfl
  have hBridge5 : q11EdgeS001G033082P08AtanUp = N3.frac (123351050369) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G033082P08AtanH0 = N3.frac (1078180880146032769716403662617289775396875975800973087158152982443928201317908502418472729227125089331) (((495 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_c0eec43a8afe38d6
  have hBridge7 : q11EdgeS001G033082P08AtanP6 = N3.frac (641496938332612474383039640177351043319707834425616227571761605752301942296320878674942522420249024054823361) (((1 * 2 ^ 396 : Nat) : Int)) := root158SharedFracBridge_3024bea0aea8212c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (8589934592 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8589934591 rfl
  have hInt10 : (0 : Int) * 8589934592 ≤ (963680081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 963680081 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G033082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 363 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 363 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (963680081 : Int) * (1078180880146032769716403662617289775396875975800973087158152982443928201317908502418472729227125089331 : Int) * (((495 * 2 ^ 363 : Nat) : Int) : Int) = (1039021437911780151348958228619726482754933247506835784511388925931956307004226372361222495597886973483630315811 : Int) * 8589934592 * ((495 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G033082P08AtanDown * q11EdgeS001G033082P08AtanH0) = N3.frac (1039021437911780151348958228619726482754933247506835784511388925931956307004226372361222495597886973483630315811) (((495 * 2 ^ 363 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (963680081 : Int) * (641496938332612474383039640177351043319707834425616227571761605752301942296320878674942522420249024054823361 : Int) * (((1 * 2 ^ 429 : Nat) : Int) : Int) = (618197821493623994255058065472320507791770554775612434661269657544068401688575830363459782676289895541323124969172241 : Int) * 8589934592 * ((1 * 2 ^ 396 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G033082P08AtanDown * q11EdgeS001G033082P08AtanP6) = N3.frac (618197821493623994255058065472320507791770554775612434661269657544068401688575830363459782676289895541323124969172241) (((1 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (618197821493623994255058065472320507791770554775612434661269657544068401688575830363459782676289895541323124969172241 : Int) * 1 * (((1 * 2 ^ 429 : Nat) : Int) : Int) = (47553678576432614942696774267101577522443888828893264204713050580312953976044294643343060205868453503178701920705557 : Int) * ((1 * 2 ^ 429 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G033082P08AtanDown * q11EdgeS001G033082P08AtanP6) / (13 : Rat)) = N3.frac (47553678576432614942696774267101577522443888828893264204713050580312953976044294643343060205868453503178701920705557) (((1 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 363 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 363 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((1 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : ((1039021437911780151348958228619726482754933247506835784511388925931956307004226372361222495597886973483630315811 : Int) * ((1 * 2 ^ 429 : Nat) : Int) - (47553678576432614942696774267101577522443888828893264204713050580312953976044294643343060205868453503178701920705557 : Int) * ((495 * 2 ^ 363 : Nat) : Int)) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (76666250209001690305522207576970950527435088600222886485671186523738006201261565583705510182324798292878492231237292455882392351589 : Int) * ((495 * 2 ^ 363 : Nat) : Int) * ((1 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G033082P08AtanDown * q11EdgeS001G033082P08AtanH0) - ((q11EdgeS001G033082P08AtanDown * q11EdgeS001G033082P08AtanP6) / (13 : Rat))) = N3.frac (76666250209001690305522207576970950527435088600222886485671186523738006201261565583705510182324798292878492231237292455882392351589) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 363 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 363 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((1 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt37 : ((1039021437911780151348958228619726482754933247506835784511388925931956307004226372361222495597886973483630315811 : Int) * ((1 * 2 ^ 429 : Nat) : Int) + (47553678576432614942696774267101577522443888828893264204713050580312953976044294643343060205868453503178701920705557 : Int) * ((495 * 2 ^ 363 : Nat) : Int)) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (76666250209048768447312875865764220333959519161970105935611790855300672121336075408141794034021707922482302000205439370783890853019 : Int) * ((495 * 2 ^ 363 : Nat) : Int) * ((1 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G033082P08AtanDown * q11EdgeS001G033082P08AtanH0) + ((q11EdgeS001G033082P08AtanDown * q11EdgeS001G033082P08AtanP6) / (13 : Rat))) = N3.frac (76666250209048768447312875865764220333959519161970105935611790855300672121336075408141794034021707922482302000205439370783890853019) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((123351050369 : Int) * 8589934592 - (963680081 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 8589934592 := rfl
  have hBridge43 : (q11EdgeS001G033082P08AtanUp - q11EdgeS001G033082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt47 : ((76666250209048768447312875865764220333959519161970105935611790855300672121336075408141794034021707922482302000205439370783890853019 : Int) * 1099511627776 + (1 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (76666250209672896225463764416486720329145794004642569005655963530520973088859327641002309850106509899959679063955816358150350818459 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G033082P08AtanDown * q11EdgeS001G033082P08AtanH0) + ((q11EdgeS001G033082P08AtanDown * q11EdgeS001G033082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G033082P08AtanUp - q11EdgeS001G033082P08AtanDown)) = N3.frac (76666250209672896225463764416486720329145794004642569005655963530520973088859327641002309850106509899959679063955816358150350818459) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G033082P08AtanSeries.lo = N3.frac (76666250209001690305522207576970950527435088600222886485671186523738006201261565583705510182324798292878492231237292455882392351589) (((495 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_337f3004e18786bc
  have hBridge52 : q11EdgeS001G033082P08AtanSeries.hi = N3.frac (76666250209672896225463764416486720329145794004642569005655963530520973088859327641002309850106509899959679063955816358150350818459) (((495 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_58f3a4756f0a847a
  have hInt53 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt54 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt55 : (76666250209001690305522207576970950527435088600222886485671186523738006201261565583705510182324798292878492231237292455882392351589 : Int) * ((495 * 2 ^ 429 : Nat) : Int) = (76666250209001690305522207576970950527435088600222886485671186523738006201261565583705510182324798292878492231237292455882392351589 : Int) * ((495 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G033082P08AtanDown * q11EdgeS001G033082P08AtanH0) - ((q11EdgeS001G033082P08AtanDown * q11EdgeS001G033082P08AtanP6) / (13 : Rat))) = q11EdgeS001G033082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt58 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt59 : (76666250209672896225463764416486720329145794004642569005655963530520973088859327641002309850106509899959679063955816358150350818459 : Int) * ((495 * 2 ^ 429 : Nat) : Int) = (76666250209672896225463764416486720329145794004642569005655963530520973088859327641002309850106509899959679063955816358150350818459 : Int) * ((495 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G033082P08AtanDown * q11EdgeS001G033082P08AtanH0) + ((q11EdgeS001G033082P08AtanDown * q11EdgeS001G033082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G033082P08AtanUp - q11EdgeS001G033082P08AtanDown)) = q11EdgeS001G033082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a9a15dfe0464ff77 : q11EdgeS001G033082P08AtanShifted.lo = N3.frac (76666250209001690305522207576970950527435088600222886485671186523738006201261565583705510182324798292878492231237292455882392351589) (((495 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS001G033082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e25ce42f45ca5449 : q11EdgeS001G033082P08AtanShifted.hi = N3.frac (76666250209672896225463764416486720329145794004642569005655963530520973088859327641002309850106509899959679063955816358150350818459) (((495 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS001G033082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P08AtanShifted_exact : atanS q11EdgeS001G033082P08AtanReduced = q11EdgeS001G033082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G033082P08AtanReduced q11EdgeS001G033082P08AtanRatio q11EdgeS001G033082P08AtanIndex q11EdgeS001G033082P08AtanSeries q11EdgeS001G033082P08AtanShifted
    q11EdgeS001G033082P08AtanIndex_exact q11EdgeS001G033082P08AtanRatio_exact q11EdgeS001G033082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082P08AtanSeries.lo = N3.frac (76666250209001690305522207576970950527435088600222886485671186523738006201261565583705510182324798292878492231237292455882392351589) (((495 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_337f3004e18786bc
  have hBridge5 : q11EdgeS001G033082P08AtanSeries.hi = N3.frac (76666250209672896225463764416486720329145794004642569005655963530520973088859327641002309850106509899959679063955816358150350818459) (((495 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_58f3a4756f0a847a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt8 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt9 : ((0 : Int) * ((495 * 2 ^ 429 : Nat) : Int) + (76666250209001690305522207576970950527435088600222886485671186523738006201261565583705510182324798292878492231237292455882392351589 : Int) * 1) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (76666250209001690305522207576970950527435088600222886485671186523738006201261565583705510182324798292878492231237292455882392351589 : Int) * 1 * ((495 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G033082P08AtanSeries.lo) = N3.frac (76666250209001690305522207576970950527435088600222886485671186523738006201261565583705510182324798292878492231237292455882392351589) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt13 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : ((0 : Int) * ((495 * 2 ^ 429 : Nat) : Int) + (76666250209672896225463764416486720329145794004642569005655963530520973088859327641002309850106509899959679063955816358150350818459 : Int) * 1) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (76666250209672896225463764416486720329145794004642569005655963530520973088859327641002309850106509899959679063955816358150350818459 : Int) * 1 * ((495 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G033082P08AtanSeries.hi) = N3.frac (76666250209672896225463764416486720329145794004642569005655963530520973088859327641002309850106509899959679063955816358150350818459) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G033082P08AtanShifted.lo = N3.frac (76666250209001690305522207576970950527435088600222886485671186523738006201261565583705510182324798292878492231237292455882392351589) (((495 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_a9a15dfe0464ff77
  have hBridge17 : q11EdgeS001G033082P08AtanShifted.hi = N3.frac (76666250209672896225463764416486720329145794004642569005655963530520973088859327641002309850106509899959679063955816358150350818459) (((495 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_e25ce42f45ca5449
  have hInt18 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt19 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt20 : (76666250209001690305522207576970950527435088600222886485671186523738006201261565583705510182324798292878492231237292455882392351589 : Int) * ((495 * 2 ^ 429 : Nat) : Int) = (76666250209001690305522207576970950527435088600222886485671186523738006201261565583705510182324798292878492231237292455882392351589 : Int) * ((495 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G033082P08AtanSeries.lo) = q11EdgeS001G033082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt24 : (76666250209672896225463764416486720329145794004642569005655963530520973088859327641002309850106509899959679063955816358150350818459 : Int) * ((495 * 2 ^ 429 : Nat) : Int) = (76666250209672896225463764416486720329145794004642569005655963530520973088859327641002309850106509899959679063955816358150350818459 : Int) * ((495 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G033082P08AtanSeries.hi) = q11EdgeS001G033082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G033082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f1cff1dafa95f7da : q11EdgeS001G033082P08AtanPositive.lo = N3.frac (19097716218912167106970485984133846077130209057477420515148773182902739838782111347108916611250910324537259559353304087631616927148492654003909649) (((9441375732421875 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS001G033082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e3e94ab44cfcd14c : q11EdgeS001G033082P08AtanPositive.hi = N3.frac (19097716218924969343973292372721612308484712554740313211586367937838205458811012076065280165942056666158527930177591437907867386637070247237749743) (((9441375732421875 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS001G033082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P08AtanPositive_exact : atanP q11EdgeS001G033082P08AtanMagnitude = q11EdgeS001G033082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G033082P08AtanMagnitude q11EdgeS001G033082P08AtanReduced q11EdgeS001G033082P08AtanShifted q11EdgeS001G033082P08AtanPositive
    q11EdgeS001G033082P08AtanReduced_exact q11EdgeS001G033082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082P08AtanMagnitude = N3.frac (5759703565478086132079) (646164594050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (646164594050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 646164594049999999999 rfl
  have hInt7 : (1 : Int) * 646164594050000000000 < (5759703565478086132079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5113538971428086132078 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G033082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G033082P08AtanShifted.lo = N3.frac (76666250209001690305522207576970950527435088600222886485671186523738006201261565583705510182324798292878492231237292455882392351589) (((495 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_a9a15dfe0464ff77
  have hBridge24 : q11EdgeS001G033082P08AtanShifted.hi = N3.frac (76666250209672896225463764416486720329145794004642569005655963530520973088859327641002309850106509899959679063955816358150350818459) (((495 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_e25ce42f45ca5449
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (((9441375732421875 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt33 : ((157079632679489661923 : Int) * ((495 * 2 ^ 429 : Nat) : Int) - (76666250209672896225463764416486720329145794004642569005655963530520973088859327641002309850106509899959679063955816358150350818459 : Int) * 100000000000000000000) * (((9441375732421875 * 2 ^ 429 : Nat) : Int) : Int) = (19097716218912167106970485984133846077130209057477420515148773182902739838782111347108916611250910324537259559353304087631616927148492654003909649 : Int) * 100000000000000000000 * ((495 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G033082P08AtanShifted.hi) = N3.frac (19097716218912167106970485984133846077130209057477420515148773182902739838782111347108916611250910324537259559353304087631616927148492654003909649) (((9441375732421875 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt42 : (((9441375732421875 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt43 : ((314159265358979323847 : Int) * ((495 * 2 ^ 429 : Nat) : Int) - (76666250209001690305522207576970950527435088600222886485671186523738006201261565583705510182324798292878492231237292455882392351589 : Int) * 200000000000000000000) * (((9441375732421875 * 2 ^ 429 : Nat) : Int) : Int) = (19097716218924969343973292372721612308484712554740313211586367937838205458811012076065280165942056666158527930177591437907867386637070247237749743 : Int) * 200000000000000000000 * ((495 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G033082P08AtanShifted.lo) = N3.frac (19097716218924969343973292372721612308484712554740313211586367937838205458811012076065280165942056666158527930177591437907867386637070247237749743) (((9441375732421875 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G033082P08AtanPositive.lo = N3.frac (19097716218912167106970485984133846077130209057477420515148773182902739838782111347108916611250910324537259559353304087631616927148492654003909649) (((9441375732421875 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_f1cff1dafa95f7da
  have hBridge46 : q11EdgeS001G033082P08AtanPositive.hi = N3.frac (19097716218924969343973292372721612308484712554740313211586367937838205458811012076065280165942056666158527930177591437907867386637070247237749743) (((9441375732421875 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_e3e94ab44cfcd14c
  have hInt47 : (((9441375732421875 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt48 : (((9441375732421875 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt49 : (19097716218912167106970485984133846077130209057477420515148773182902739838782111347108916611250910324537259559353304087631616927148492654003909649 : Int) * ((9441375732421875 * 2 ^ 429 : Nat) : Int) = (19097716218912167106970485984133846077130209057477420515148773182902739838782111347108916611250910324537259559353304087631616927148492654003909649 : Int) * ((9441375732421875 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G033082P08AtanShifted.hi) = q11EdgeS001G033082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((9441375732421875 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt52 : (((9441375732421875 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt53 : (19097716218924969343973292372721612308484712554740313211586367937838205458811012076065280165942056666158527930177591437907867386637070247237749743 : Int) * ((9441375732421875 * 2 ^ 429 : Nat) : Int) = (19097716218924969343973292372721612308484712554740313211586367937838205458811012076065280165942056666158527930177591437907867386637070247237749743 : Int) * ((9441375732421875 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G033082P08AtanShifted.lo) = q11EdgeS001G033082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G033082P08AtanValue_exact : atanI q11EdgeS001G033082P08AtanArgument = q11EdgeS001G033082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G033082P08AtanArgument q11EdgeS001G033082P08AtanMagnitude q11EdgeS001G033082P08AtanPositive q11EdgeS001G033082P08AtanValue
    q11EdgeS001G033082P08AtanMagnitude_exact q11EdgeS001G033082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082P08AtanArgument = N3.frac (5759703565478086132079) (646164594050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (646164594050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 646164594049999999999 rfl
  have hInt7 : (0 : Int) * 646164594050000000000 ≤ (5759703565478086132079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5759703565478086132079 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G033082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G033082P08AtanPositive.lo = N3.frac (19097716218912167106970485984133846077130209057477420515148773182902739838782111347108916611250910324537259559353304087631616927148492654003909649) (((9441375732421875 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_f1cff1dafa95f7da
  have hBridge10 : q11EdgeS001G033082P08AtanPositive.hi = N3.frac (19097716218924969343973292372721612308484712554740313211586367937838205458811012076065280165942056666158527930177591437907867386637070247237749743) (((9441375732421875 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_e3e94ab44cfcd14c
  have hInt11 : 0 < ((9441375732421875 * 2 ^ 429) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 9441375732421875 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt12 : (1604271399463 : Int) * ((9441375732421875 * 2 ^ 429 : Nat) : Int) ≤ (19097716218912167106970485984133846077130209057477420515148773182902739838782111347108916611250910324537259559353304087631616927148492654003909649 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5105666981212476417469243399692863557534090284188239505714448543468391212372162460311224062973410944261234675503133965426709668617062040022810624 rfl
  have hInt13 : (19097716218912167106970485984133846077130209057477420515148773182902739838782111347108916611250910324537259559353304087631616927148492654003909649 : Int) * 1099511627776 < ((1604271399463 : Int)+1) * ((9441375732421875 * 2 ^ 429 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7983241200834445841778679699356003031068322438504528636121597602964843454106802187027522303732951695721071322592328528997559131382937959977189375 rfl
  have hBridge14 : (rdn q11EdgeS001G033082P08AtanPositive.lo) = N3.frac (1604271399463) 1099511627776 := root129_rdn_cert (1604271399463 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((9441375732421875 * 2 ^ 429) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 9441375732421875 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt16 : ((1604271399465 : Int)-1) * ((9441375732421875 * 2 ^ 429 : Nat) : Int) < (19097716218924969343973292372721612308484712554740313211586367937838205458811012076065280165942056666158527930177591437907867386637070247237749743 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6092967245295345954528159176999146552739586824017116765212016107496905204617467505076392707695213611034700054813697457156334884036987601255661567 rfl
  have hInt17 : (19097716218924969343973292372721612308484712554740313211586367937838205458811012076065280165942056666158527930177591437907867386637070247237749743 : Int) * 1099511627776 ≤ (1604271399465 : Int) * ((9441375732421875 * 2 ^ 429 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6995940936751576304719763922049720035862825898675651376624030038936329461861497142262353659011149028947605943281765037267933915963012398744338432 rfl
  have hBridge18 : (rup q11EdgeS001G033082P08AtanPositive.hi) = N3.frac (1604271399465) 1099511627776 := root129_rup_cert (1604271399465 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G033082P08AtanValue.lo = N3.frac (1604271399463) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G033082P08AtanValue.hi = N3.frac (1604271399465) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1604271399463 : Int) * 1099511627776 = (1604271399463 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G033082P08AtanPositive.lo) = q11EdgeS001G033082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1604271399465 : Int) * 1099511627776 = (1604271399465 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G033082P08AtanPositive.hi) = q11EdgeS001G033082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G033082P08 : EV := ⟨⟨((-873418226561 : Rat) / 1099511627776), ((-436709112247 : Rat) / 549755813888)⟩, ⟨((158903740211 : Rat) / 1099511627776), ((79451871005 : Rat) / 549755813888)⟩, ⟨((1604271399463 : Rat) / 1099511627776), ((1604271399465 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G033082P08AtU_exact : edge q11EdgeS001G033082P08U q11EdgeS001G033082Y = q11EdgeS001G033082P08 := by
  refine q11Edge082_exact q11EdgeS001G033082P08U q11EdgeS001G033082Y q11EdgeS001G033082P08LogArgument q11EdgeS001G033082P08AtanArgument q11EdgeS001G033082P08LogValue q11EdgeS001G033082P08AtanValue q11EdgeS001G033082P08
    q11EdgeS001G033082P08LogArgument_exact q11EdgeS001G033082P08AtanArgument_exact q11EdgeS001G033082P08LogValue_exact q11EdgeS001G033082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082P08U = N3.frac (5759703565478086132079) (5015923749837104605000) := rfl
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
  have hInt18 : (0 : Int) * 5015923749837104605000 ≤ (5759703565478086132079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5759703565478086132079 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G033082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003184749967420921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003184749967420920 rfl
  have hInt22 : (0 : Int) * 1003184749967420921 ≤ (129232918810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129232918810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G033082P08LogValue.lo = N3.frac (158903740211) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G033082P08LogValue.hi = N3.frac (79451871005) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (158903740211 : Int) * (1099511627776 : Int) = (158903740211 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P08LogValue.lo) = N3.frac (158903740211) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (79451871005 : Int) * (549755813888 : Int) = (79451871005 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P08LogValue.hi) = N3.frac (79451871005) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G033082P08AtanValue.lo = N3.frac (1604271399463) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G033082P08AtanValue.hi = N3.frac (1604271399465) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((158903740211 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-940607887565 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P08LogValue.lo) - (1 : Rat)) = N3.frac (-940607887565) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1103013297396738539817267101696000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5759703565478086132079 : Int) * (-940607887565 : Int) * (1103013297396738539817267101696000 : Int) = (-1083524520744988251198789954339527 : Int) * 5015923749837104605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G033082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P08LogValue.lo) - (1 : Rat))) = N3.frac (-1083524520744988251198789954339527) (1103013297396738539817267101696000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003184749967420921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8617291385912019842322399232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (129232918810000000 : Int) * (1604271399463 : Int) * (8617291385912019842322399232 : Int) = (1619724027468804348429921875 : Int) * 1003184749967420921 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G033082Y * q11EdgeS001G033082P08AtanValue.lo) = N3.frac (1619724027468804348429921875) (8617291385912019842322399232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1103013297396738539817267101696000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8617291385912019842322399232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1103013297396738539817267101696000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1083524520744988251198789954339527 : Int) * 8617291385912019842322399232 + (1619724027468804348429921875 : Int) * 1103013297396738539817267101696000) * (1103013297396738539817267101696000 : Int) = (-876199845228981294599759954339527 : Int) * 1103013297396738539817267101696000 * 8617291385912019842322399232 := rfl
  have hBridge57 : ((q11EdgeS001G033082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082P08AtanValue.lo)) = N3.frac (-876199845228981294599759954339527) (1103013297396738539817267101696000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((79451871005 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-470303942883 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P08LogValue.hi) - (1 : Rat)) = N3.frac (-470303942883) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2757533243491846349543167754240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5759703565478086132079 : Int) * (-470303942883 : Int) * (2757533243491846349543167754240000 : Int) = (-2708811296681617270849436410043757 : Int) * 5015923749837104605000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G033082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P08LogValue.hi) - (1 : Rat))) = N3.frac (-2708811296681617270849436410043757) (2757533243491846349543167754240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003184749967420921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8617291385912019842322399232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (129232918810000000 : Int) * (1604271399465 : Int) * (8617291385912019842322399232 : Int) = (1619724027470823612786328125 : Int) * 1003184749967420921 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G033082Y * q11EdgeS001G033082P08AtanValue.hi) = N3.frac (1619724027470823612786328125) (8617291385912019842322399232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2757533243491846349543167754240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8617291385912019842322399232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2757533243491846349543167754240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2708811296681617270849436410043757 : Int) * 8617291385912019842322399232 + (1619724027470823612786328125 : Int) * 2757533243491846349543167754240000) * (2757533243491846349543167754240000 : Int) = (-2190499607890953714757811410043757 : Int) * 2757533243491846349543167754240000 * 8617291385912019842322399232 := rfl
  have hBridge77 : ((q11EdgeS001G033082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082P08AtanValue.hi)) = N3.frac (-2190499607890953714757811410043757) (2757533243491846349543167754240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1103013297396738539817267101696000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-873418226561 : Int) * 1103013297396738539817267101696000 ≤ (-876199845228981294599759954339527 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 663762796960251154255988599554048 rfl
  have hInt80 : (-876199845228981294599759954339527 : Int) * 1099511627776 < ((-873418226561 : Int)+1) * 1103013297396738539817267101696000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 439250500436487385561278502141951 rfl
  have hBridge81 : (rdn ((q11EdgeS001G033082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082P08AtanValue.lo))) = N3.frac (-873418226561) 1099511627776 := root129_rdn_cert (-873418226561 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2757533243491846349543167754240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-873418224494 : Int)-1) * 2757533243491846349543167754240000 < (-2190499607890953714757811410043757 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1714699408905517197800253652205567 rfl
  have hInt84 : (-2190499607890953714757811410043757 : Int) * 1099511627776 ≤ (-873418224494 : Int) * 2757533243491846349543167754240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1042833834586329151742914102034432 rfl
  have hBridge85 : (rup ((q11EdgeS001G033082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082P08AtanValue.hi))) = N3.frac (-873418224494) 1099511627776 := root129_rup_cert (-873418224494 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G033082P08.g.lo = N3.frac (-873418226561) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-873418226561 : Int) * 1099511627776 = (-873418226561 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G033082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082P08AtanValue.lo))) = q11EdgeS001G033082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G033082P08.g.hi = N3.frac (-436709112247) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-873418224494 : Int) * 549755813888 = (-436709112247 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G033082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082P08AtanValue.hi))) = q11EdgeS001G033082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G033082P08.l.lo = N3.frac (158903740211) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (158903740211 : Int) * 1099511627776 = (158903740211 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P08LogValue.lo) = q11EdgeS001G033082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G033082P08.l.hi = N3.frac (79451871005) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (79451871005 : Int) * 549755813888 = (79451871005 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P08LogValue.hi) = q11EdgeS001G033082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G033082P08.a.lo = N3.frac (1604271399463) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1604271399463 : Int) * 1099511627776 = (1604271399463 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G033082P08AtanValue.lo = q11EdgeS001G033082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G033082P08.a.hi = N3.frac (1604271399465) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1604271399465 : Int) * 1099511627776 = (1604271399465 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G033082P08AtanValue.hi = q11EdgeS001G033082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G033082P08_exact : edge (q11EdgeS001G033082X - pinnedEdge 8) q11EdgeS001G033082Y = q11EdgeS001G033082P08 := by
  rw [q11EdgeS001G033082P08U_exact]
  exact q11EdgeS001G033082P08AtU_exact

end Li2Lean.P0.Q11Data
end
