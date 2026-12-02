/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G003.Coordinates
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
def q11EdgeS002G003082E0U : Rat := ((3007227814905353327849 : Rat) / 1255141045903107005000)
def q11EdgeS002G003082E0LogArgument : Rat := ((9077119329266030320980236832419258878966801 : Rat) / 1575379045110745365820642712480070025000000)
def q11EdgeS002G003082E0AtanArgument : Rat := ((3007227814905353327849 : Rat) / 183576138225000000000)
theorem q11EdgeS002G003082E0U_exact : q11EdgeS002G003082X = q11EdgeS002G003082E0U := by
  have hBridge1 : q11EdgeS002G003082X = N3.frac (3007227814905353327849) (1255141045903107005000) := rfl
  have hBridge2 : q11EdgeS002G003082E0U = N3.frac (3007227814905353327849) (1255141045903107005000) := rfl
  have hInt3 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3007227814905353327849 : Int) * 1255141045903107005000 = (3007227814905353327849 : Int) * 1255141045903107005000 := rfl
  have hBridge6 : q11EdgeS002G003082X = q11EdgeS002G003082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS002G003082E0LogArgument_exact : q11EdgeS002G003082E0U ^ 2 + q11EdgeS002G003082Y ^ 2 = q11EdgeS002G003082E0LogArgument := by
  have hBridge1 : q11EdgeS002G003082E0U = N3.frac (3007227814905353327849) (1255141045903107005000) := rfl
  have hInt2 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3007227814905353327849 : Int) * (3007227814905353327849 : Int) * (1575379045110745365820642712480070025000000 : Int) = (9043419130740426014829611832419258878966801 : Int) * 1255141045903107005000 * 1255141045903107005000 := rfl
  have hBridge6 : (q11EdgeS002G003082E0U * q11EdgeS002G003082E0U) = N3.frac (9043419130740426014829611832419258878966801) (1575379045110745365820642712480070025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082E0U ^ 2) = (q11EdgeS002G003082E0U * q11EdgeS002G003082E0U) := pow_two q11EdgeS002G003082E0U
  have hBridge8 : (q11EdgeS002G003082E0U ^ 2) = N3.frac (9043419130740426014829611832419258878966801) (1575379045110745365820642712480070025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082Y = N3.frac (36715227645000000) (251028209180621401) := rfl
  have hInt10 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63015161804429814632825708499202801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (36715227645000000 : Int) * (36715227645000000 : Int) * (63015161804429814632825708499202801 : Int) = (1348007941024172246025000000000000 : Int) * 251028209180621401 * 251028209180621401 := rfl
  have hBridge14 : (q11EdgeS002G003082Y * q11EdgeS002G003082Y) = N3.frac (1348007941024172246025000000000000) (63015161804429814632825708499202801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G003082Y ^ 2) = (q11EdgeS002G003082Y * q11EdgeS002G003082Y) := pow_two q11EdgeS002G003082Y
  have hBridge16 : (q11EdgeS002G003082Y ^ 2) = N3.frac (1348007941024172246025000000000000) (63015161804429814632825708499202801) := hBridge15.trans hBridge14
  have hInt17 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63015161804429814632825708499202801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((9043419130740426014829611832419258878966801 : Int) * 63015161804429814632825708499202801 + (1348007941024172246025000000000000 : Int) * 1575379045110745365820642712480070025000000) * (1575379045110745365820642712480070025000000 : Int) = (9077119329266030320980236832419258878966801 : Int) * 1575379045110745365820642712480070025000000 * 63015161804429814632825708499202801 := rfl
  have hBridge21 : ((q11EdgeS002G003082E0U ^ 2) + (q11EdgeS002G003082Y ^ 2)) = N3.frac (9077119329266030320980236832419258878966801) (1575379045110745365820642712480070025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G003082E0LogArgument = N3.frac (9077119329266030320980236832419258878966801) (1575379045110745365820642712480070025000000) := rfl
  have hInt23 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9077119329266030320980236832419258878966801 : Int) * 1575379045110745365820642712480070025000000 = (9077119329266030320980236832419258878966801 : Int) * 1575379045110745365820642712480070025000000 := rfl
  have hBridge26 : ((q11EdgeS002G003082E0U ^ 2) + (q11EdgeS002G003082Y ^ 2)) = q11EdgeS002G003082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G003082E0AtanArgument_exact : q11EdgeS002G003082E0U / q11EdgeS002G003082Y = q11EdgeS002G003082E0AtanArgument := by
  have hBridge1 : q11EdgeS002G003082E0U = N3.frac (3007227814905353327849) (1255141045903107005000) := rfl
  have hBridge2 : q11EdgeS002G003082Y = N3.frac (36715227645000000) (251028209180621401) := rfl
  have hInt3 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (183576138225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (36715227645000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3007227814905353327849 : Int) * 251028209180621401 * (183576138225000000000 : Int) = (3007227814905353327849 : Int) * 1255141045903107005000 * (36715227645000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G003082E0U / q11EdgeS002G003082Y) = N3.frac (3007227814905353327849) (183576138225000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G003082E0AtanArgument = N3.frac (3007227814905353327849) (183576138225000000000) := rfl
  have hInt10 : (183576138225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (183576138225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3007227814905353327849 : Int) * 183576138225000000000 = (3007227814905353327849 : Int) * 183576138225000000000 := rfl
  have hBridge13 : (q11EdgeS002G003082E0U / q11EdgeS002G003082Y) = q11EdgeS002G003082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G003082E0LogK : Int := 3
def q11EdgeS002G003082E0LogDown : Rat := ((791904516583 : Rat) / 1099511627776)
def q11EdgeS002G003082E0LogUp : Rat := ((98988064573 : Rat) / 137438953472)
def q11EdgeS002G003082E0LogY : Rat := ((-307607111193 : Rat) / 1891416144359)
theorem q11EdgeS002G003082E0LogK_exact : logRed q11EdgeS002G003082E0LogArgument = q11EdgeS002G003082E0LogK := by
  have hBridge1 : q11EdgeS002G003082E0LogArgument = N3.frac (9077119329266030320980236832419258878966801) (1575379045110745365820642712480070025000000) := rfl
  have hInt2 : (1575379045110745365820642712480070025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (554777283410431040557746640584110566273201 : Int) * 9077119329266030320980236832419258878966801 + (-3196551089283099482575315684078582394511279 : Int) * 1575379045110745365820642712480070025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G003082E0LogArgument.num = (9077119329266030320980236832419258878966801 : Int) ∧ q11EdgeS002G003082E0LogArgument.den = (1575379045110745365820642712480070025000000 : Nat) := N3.canonical hInt2 (554777283410431040557746640584110566273201) (-3196551089283099482575315684078582394511279) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 9077119329266030320980236832419258878966801 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (9077119329266030320980236832419258878966801 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 9077119329266030320980236832419258878966801 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1575379045110745365820642712480070025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1575379045110745365820642712480070025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1575379045110745365820642712480070025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6301516180442981463282570849920280100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9077119329266030320980236832419258878966801 : Int) * 1 * (6301516180442981463282570849920280100000000 : Int) = (9077119329266030320980236832419258878966801 : Int) * 1575379045110745365820642712480070025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G003082E0LogArgument / pow2z (2 : Int)) = N3.frac (9077119329266030320980236832419258878966801) (6301516180442981463282570849920280100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (6301516180442981463282570849920280100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6301516180442981463282570849920280099999999 rfl
  have hInt41 : (4 : Int) * 6301516180442981463282570849920280100000000 < (9077119329266030320980236832419258878966801 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2025293266026165109810427097576656236900402 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G003082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G003082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G003082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 9077119329266030320980236832419258878966801 : Int) - (Nat.log2 1575379045110745365820642712480070025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G003082E0LogArgument (2) he hBridge42
theorem q11EdgeS002G003082E0LogDown_exact : rdn (q11EdgeS002G003082E0LogArgument / pow2z q11EdgeS002G003082E0LogK) = q11EdgeS002G003082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G003082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G003082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G003082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082E0LogArgument = N3.frac (9077119329266030320980236832419258878966801) (1575379045110745365820642712480070025000000) := rfl
  have hInt10 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12603032360885962926565141699840560200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9077119329266030320980236832419258878966801 : Int) * 1 * (12603032360885962926565141699840560200000000 : Int) = (9077119329266030320980236832419258878966801 : Int) * 1575379045110745365820642712480070025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082E0LogArgument / pow2z q11EdgeS002G003082E0LogK) = N3.frac (9077119329266030320980236832419258878966801) (12603032360885962926565141699840560200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12603032360885962926565141699840560200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (791904516583 : Int) * 12603032360885962926565141699840560200000000 ≤ (9077119329266030320980236832419258878966801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10982644610723497068155744747418539973464576 rfl
  have hInt18 : (9077119329266030320980236832419258878966801 : Int) * 1099511627776 < ((791904516583 : Int)+1) * 12603032360885962926565141699840560200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1620387750162465858409396952422020226535423 rfl
  have hBridge19 : (rdn (q11EdgeS002G003082E0LogArgument / pow2z q11EdgeS002G003082E0LogK)) = N3.frac (791904516583) 1099511627776 := root129_rdn_cert (791904516583 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G003082E0LogDown = N3.frac (791904516583) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (791904516583 : Int) * 1099511627776 = (791904516583 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G003082E0LogArgument / pow2z q11EdgeS002G003082E0LogK)) = q11EdgeS002G003082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G003082E0LogUp_exact : rup (q11EdgeS002G003082E0LogArgument / pow2z q11EdgeS002G003082E0LogK) = q11EdgeS002G003082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G003082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G003082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G003082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082E0LogArgument = N3.frac (9077119329266030320980236832419258878966801) (1575379045110745365820642712480070025000000) := rfl
  have hInt10 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12603032360885962926565141699840560200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9077119329266030320980236832419258878966801 : Int) * 1 * (12603032360885962926565141699840560200000000 : Int) = (9077119329266030320980236832419258878966801 : Int) * 1575379045110745365820642712480070025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082E0LogArgument / pow2z q11EdgeS002G003082E0LogK) = N3.frac (9077119329266030320980236832419258878966801) (12603032360885962926565141699840560200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12603032360885962926565141699840560200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((791904516584 : Int)-1) * 12603032360885962926565141699840560200000000 < (9077119329266030320980236832419258878966801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10982644610723497068155744747418539973464575 rfl
  have hInt18 : (9077119329266030320980236832419258878966801 : Int) * 1099511627776 ≤ (791904516584 : Int) * 12603032360885962926565141699840560200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1620387750162465858409396952422020226535424 rfl
  have hBridge19 : (rup (q11EdgeS002G003082E0LogArgument / pow2z q11EdgeS002G003082E0LogK)) = N3.frac (791904516584) 1099511627776 := root129_rup_cert (791904516584 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G003082E0LogUp = N3.frac (98988064573) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (791904516584 : Int) * 137438953472 = (98988064573 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G003082E0LogArgument / pow2z q11EdgeS002G003082E0LogK)) = q11EdgeS002G003082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G003082E0LogY_exact : logCoordinate q11EdgeS002G003082E0LogDown = q11EdgeS002G003082E0LogY := by
  have hBridge1 : q11EdgeS002G003082E0LogDown = N3.frac (791904516583) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((791904516583 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-307607111193 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G003082E0LogDown - (1 : Rat)) = N3.frac (-307607111193) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((791904516583 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1891416144359 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G003082E0LogDown + (1 : Rat)) = N3.frac (1891416144359) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1891416144359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1891416144359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-307607111193 : Int) * 1099511627776 * (1891416144359 : Int) = (-307607111193 : Int) * 1099511627776 * (1891416144359 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G003082E0LogDown - (1 : Rat)) / (q11EdgeS002G003082E0LogDown + (1 : Rat))) = N3.frac (-307607111193) (1891416144359) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G003082E0LogDown = ((q11EdgeS002G003082E0LogDown - (1 : Rat)) / (q11EdgeS002G003082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G003082E0LogDown = N3.frac (-307607111193) (1891416144359) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G003082E0LogY = N3.frac (-307607111193) (1891416144359) := rfl
  have hInt23 : (1891416144359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1891416144359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-307607111193 : Int) * 1891416144359 = (-307607111193 : Int) * 1891416144359 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G003082E0LogDown = q11EdgeS002G003082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G003082E0LogH0 : Rat := ((32516753882730335209211039827020386588018240598654596312834472593263655495846169482611607823567301237835952165810555480301396 : Rat) / 32228018647950517817502858599356694182067354550163258586096148346302146714733570824783090307021354080631849363750545511762055)
def q11EdgeS002G003082E0LogH1 : Rat := ((9154366530126163056088939569455837959248314435472054010186173473110164531099104994393954705099504727 : Rat) / 27025931871180383083579892585619429667956486637194478720355870155362512431460651886478087031924356965)
def q11EdgeS002G003082E0LogH2 : Rat := ((513349134382520743613211893362851712702301191964775852215546690517178978976 : Rat) / 2518171124064336567092796499110877878704544240978252046985202282332977681255)
def q11EdgeS002G003082E0LogH3 : Rat := ((20534116217915363827342461228091540374924222502705 : Rat) / 140780029498264706564632367308937398288508801177771)
def q11EdgeS002G003082E0LogH4 : Rat := ((40203604556269044795678932 : Rat) / 354168048083044687224567219)
def q11EdgeS002G003082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G003082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G003082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G003082E0LogP1 : Rat := ((94622134856502665883249 : Rat) / 3577455031141865527520881)
def q11EdgeS002G003082E0LogP2 : Rat := ((8953348404802176778720847131844470497298796001 : Rat) / 12798184499842246051330215209903399844409891016161)
def q11EdgeS002G003082E0LogP3 : Rat := ((847184940176444591942411579871541851665258168050076932416506934087249 : Rat) / 45784929528442483038050845438379597794628077108695491763367314224235957841)
def q11EdgeS002G003082E0LogP4 : Rat := ((80162447657773683579615803243174289950257220642116675998820020670958322086021444044213592001 : Rat) / 163793526492002321718666015670420785866402949316330174062762849426439469281579708402897497163177921)
def q11EdgeS002G003082E0LogP5 : Rat := ((7585141932701197751953575887081895650934593066674405499735615946669984780151356013434073522113623942686793586291249 : Rat) / 585963975417282142136415610897394439673951900912059247019929969932766303904246742268783460127660983284215442977282645668401)
def q11EdgeS002G003082E0LogP6 : Rat := ((717722322861766002107245569523278916037376937356922485655799806039657990620765037974257620929252108936405446804773326622895982976744388001 : Rat) / 2096259771924444412213182392993023009012149332500920449548869034036333422984116639334587110457230775492123749532683014688987590884582936870729381281)
theorem q11EdgeS002G003082E0LogH6_exact : hsum (q11EdgeS002G003082E0LogY ^ 2) 6 0 = q11EdgeS002G003082E0LogH6 := by
  have hBridge1 : q11EdgeS002G003082E0LogY = N3.frac (-307607111193) (1891416144359) := rfl
  have hInt2 : (1891416144359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1891416144359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3577455031141865527520881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-307607111193 : Int) * (-307607111193 : Int) * (3577455031141865527520881 : Int) = (94622134856502665883249 : Int) * 1891416144359 * 1891416144359 := rfl
  have hBridge6 : (q11EdgeS002G003082E0LogY * q11EdgeS002G003082E0LogY) = N3.frac (94622134856502665883249) (3577455031141865527520881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082E0LogY ^ 2) = (q11EdgeS002G003082E0LogY * q11EdgeS002G003082E0LogY) := pow_two q11EdgeS002G003082E0LogY
  have hBridge8 : (q11EdgeS002G003082E0LogY ^ 2) = N3.frac (94622134856502665883249) (3577455031141865527520881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G003082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G003082E0LogH5_exact : hsum (q11EdgeS002G003082E0LogY ^ 2) 5 1 = q11EdgeS002G003082E0LogH5 := by
  have hBridge1 : q11EdgeS002G003082E0LogY = N3.frac (-307607111193) (1891416144359) := rfl
  have hInt2 : (1891416144359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1891416144359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3577455031141865527520881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-307607111193 : Int) * (-307607111193 : Int) * (3577455031141865527520881 : Int) = (94622134856502665883249 : Int) * 1891416144359 * 1891416144359 := rfl
  have hBridge6 : (q11EdgeS002G003082E0LogY * q11EdgeS002G003082E0LogY) = N3.frac (94622134856502665883249) (3577455031141865527520881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082E0LogY ^ 2) = (q11EdgeS002G003082E0LogY * q11EdgeS002G003082E0LogY) := pow_two q11EdgeS002G003082E0LogY
  have hBridge8 : (q11EdgeS002G003082E0LogY ^ 2) = N3.frac (94622134856502665883249) (3577455031141865527520881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3577455031141865527520881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94622134856502665883249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3577455031141865527520881 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G003082E0LogY ^ 2) * q11EdgeS002G003082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G003082E0LogY ^ 2) * q11EdgeS002G003082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G003082E0LogY ^ 2) * q11EdgeS002G003082E0LogH6)) = q11EdgeS002G003082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082E0LogY ^ 2) 5 0 q11EdgeS002G003082E0LogH6 q11EdgeS002G003082E0LogH5 q11EdgeS002G003082E0LogH6_exact hBridge32
theorem q11EdgeS002G003082E0LogH4_exact : hsum (q11EdgeS002G003082E0LogY ^ 2) 4 2 = q11EdgeS002G003082E0LogH4 := by
  have hBridge1 : q11EdgeS002G003082E0LogY = N3.frac (-307607111193) (1891416144359) := rfl
  have hInt2 : (1891416144359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1891416144359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3577455031141865527520881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-307607111193 : Int) * (-307607111193 : Int) * (3577455031141865527520881 : Int) = (94622134856502665883249 : Int) * 1891416144359 * 1891416144359 := rfl
  have hBridge6 : (q11EdgeS002G003082E0LogY * q11EdgeS002G003082E0LogY) = N3.frac (94622134856502665883249) (3577455031141865527520881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082E0LogY ^ 2) = (q11EdgeS002G003082E0LogY * q11EdgeS002G003082E0LogY) := pow_two q11EdgeS002G003082E0LogY
  have hBridge8 : (q11EdgeS002G003082E0LogY ^ 2) = N3.frac (94622134856502665883249) (3577455031141865527520881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082E0LogH4 = N3.frac (40203604556269044795678932) (354168048083044687224567219) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3577455031141865527520881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39352005342560520802729691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94622134856502665883249 : Int) * (1 : Int) * (39352005342560520802729691 : Int) = (94622134856502665883249 : Int) * 3577455031141865527520881 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G003082E0LogY ^ 2) * q11EdgeS002G003082E0LogH5) = N3.frac (94622134856502665883249) (39352005342560520802729691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39352005342560520802729691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (354168048083044687224567219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39352005342560520802729691 + (94622134856502665883249 : Int) * 9) * (354168048083044687224567219 : Int) = (40203604556269044795678932 : Int) * 9 * 39352005342560520802729691 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G003082E0LogY ^ 2) * q11EdgeS002G003082E0LogH5)) = N3.frac (40203604556269044795678932) (354168048083044687224567219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (354168048083044687224567219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (354168048083044687224567219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40203604556269044795678932 : Int) * 354168048083044687224567219 = (40203604556269044795678932 : Int) * 354168048083044687224567219 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G003082E0LogY ^ 2) * q11EdgeS002G003082E0LogH5)) = q11EdgeS002G003082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082E0LogY ^ 2) 4 1 q11EdgeS002G003082E0LogH5 q11EdgeS002G003082E0LogH4 q11EdgeS002G003082E0LogH5_exact hBridge32
theorem q11EdgeS002G003082E0LogH3_exact : hsum (q11EdgeS002G003082E0LogY ^ 2) 3 3 = q11EdgeS002G003082E0LogH3 := by
  have hBridge1 : q11EdgeS002G003082E0LogY = N3.frac (-307607111193) (1891416144359) := rfl
  have hInt2 : (1891416144359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1891416144359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3577455031141865527520881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-307607111193 : Int) * (-307607111193 : Int) * (3577455031141865527520881 : Int) = (94622134856502665883249 : Int) * 1891416144359 * 1891416144359 := rfl
  have hBridge6 : (q11EdgeS002G003082E0LogY * q11EdgeS002G003082E0LogY) = N3.frac (94622134856502665883249) (3577455031141865527520881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082E0LogY ^ 2) = (q11EdgeS002G003082E0LogY * q11EdgeS002G003082E0LogY) := pow_two q11EdgeS002G003082E0LogY
  have hBridge8 : (q11EdgeS002G003082E0LogY ^ 2) = N3.frac (94622134856502665883249) (3577455031141865527520881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082E0LogH3 = N3.frac (20534116217915363827342461228091540374924222502705) (140780029498264706564632367308937398288508801177771) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082E0LogH4 = N3.frac (40203604556269044795678932) (354168048083044687224567219) := rfl
  have hInt19 : (3577455031141865527520881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (354168048083044687224567219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (140780029498264706564632367308937398288508801177771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94622134856502665883249 : Int) * (40203604556269044795678932 : Int) * (140780029498264706564632367308937398288508801177771 : Int) = (422683432448977175252123041100483476565822334452 : Int) * 3577455031141865527520881 * 354168048083044687224567219 := rfl
  have hBridge23 : ((q11EdgeS002G003082E0LogY ^ 2) * q11EdgeS002G003082E0LogH4) = N3.frac (422683432448977175252123041100483476565822334452) (140780029498264706564632367308937398288508801177771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (140780029498264706564632367308937398288508801177771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (140780029498264706564632367308937398288508801177771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 140780029498264706564632367308937398288508801177771 + (422683432448977175252123041100483476565822334452 : Int) * 7) * (140780029498264706564632367308937398288508801177771 : Int) = (20534116217915363827342461228091540374924222502705 : Int) * 7 * 140780029498264706564632367308937398288508801177771 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G003082E0LogY ^ 2) * q11EdgeS002G003082E0LogH4)) = N3.frac (20534116217915363827342461228091540374924222502705) (140780029498264706564632367308937398288508801177771) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (140780029498264706564632367308937398288508801177771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (140780029498264706564632367308937398288508801177771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20534116217915363827342461228091540374924222502705 : Int) * 140780029498264706564632367308937398288508801177771 = (20534116217915363827342461228091540374924222502705 : Int) * 140780029498264706564632367308937398288508801177771 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G003082E0LogY ^ 2) * q11EdgeS002G003082E0LogH4)) = q11EdgeS002G003082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082E0LogY ^ 2) 3 2 q11EdgeS002G003082E0LogH4 q11EdgeS002G003082E0LogH3 q11EdgeS002G003082E0LogH4_exact hBridge32
theorem q11EdgeS002G003082E0LogH2_exact : hsum (q11EdgeS002G003082E0LogY ^ 2) 2 4 = q11EdgeS002G003082E0LogH2 := by
  have hBridge1 : q11EdgeS002G003082E0LogY = N3.frac (-307607111193) (1891416144359) := rfl
  have hInt2 : (1891416144359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1891416144359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3577455031141865527520881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-307607111193 : Int) * (-307607111193 : Int) * (3577455031141865527520881 : Int) = (94622134856502665883249 : Int) * 1891416144359 * 1891416144359 := rfl
  have hBridge6 : (q11EdgeS002G003082E0LogY * q11EdgeS002G003082E0LogY) = N3.frac (94622134856502665883249) (3577455031141865527520881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082E0LogY ^ 2) = (q11EdgeS002G003082E0LogY * q11EdgeS002G003082E0LogY) := pow_two q11EdgeS002G003082E0LogY
  have hBridge8 : (q11EdgeS002G003082E0LogY ^ 2) = N3.frac (94622134856502665883249) (3577455031141865527520881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082E0LogH2 = N3.frac (513349134382520743613211893362851712702301191964775852215546690517178978976) (2518171124064336567092796499110877878704544240978252046985202282332977681255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082E0LogH3 = N3.frac (20534116217915363827342461228091540374924222502705) (140780029498264706564632367308937398288508801177771) := rfl
  have hInt19 : (3577455031141865527520881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (140780029498264706564632367308937398288508801177771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (503634224812867313418559299822175575740908848195650409397040456466595536251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94622134856502665883249 : Int) * (20534116217915363827342461228091540374924222502705 : Int) * (503634224812867313418559299822175575740908848195650409397040456466595536251 : Int) = (1942981913930686038930518708135227392278468753825088563701246810116688545 : Int) * 3577455031141865527520881 * 140780029498264706564632367308937398288508801177771 := rfl
  have hBridge23 : ((q11EdgeS002G003082E0LogY ^ 2) * q11EdgeS002G003082E0LogH3) = N3.frac (1942981913930686038930518708135227392278468753825088563701246810116688545) (503634224812867313418559299822175575740908848195650409397040456466595536251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (503634224812867313418559299822175575740908848195650409397040456466595536251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2518171124064336567092796499110877878704544240978252046985202282332977681255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 503634224812867313418559299822175575740908848195650409397040456466595536251 + (1942981913930686038930518708135227392278468753825088563701246810116688545 : Int) * 5) * (2518171124064336567092796499110877878704544240978252046985202282332977681255 : Int) = (513349134382520743613211893362851712702301191964775852215546690517178978976 : Int) * 5 * 503634224812867313418559299822175575740908848195650409397040456466595536251 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G003082E0LogY ^ 2) * q11EdgeS002G003082E0LogH3)) = N3.frac (513349134382520743613211893362851712702301191964775852215546690517178978976) (2518171124064336567092796499110877878704544240978252046985202282332977681255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2518171124064336567092796499110877878704544240978252046985202282332977681255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2518171124064336567092796499110877878704544240978252046985202282332977681255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (513349134382520743613211893362851712702301191964775852215546690517178978976 : Int) * 2518171124064336567092796499110877878704544240978252046985202282332977681255 = (513349134382520743613211893362851712702301191964775852215546690517178978976 : Int) * 2518171124064336567092796499110877878704544240978252046985202282332977681255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G003082E0LogY ^ 2) * q11EdgeS002G003082E0LogH3)) = q11EdgeS002G003082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082E0LogY ^ 2) 2 3 q11EdgeS002G003082E0LogH3 q11EdgeS002G003082E0LogH2 q11EdgeS002G003082E0LogH3_exact hBridge32
theorem q11EdgeS002G003082E0LogH1_exact : hsum (q11EdgeS002G003082E0LogY ^ 2) 1 5 = q11EdgeS002G003082E0LogH1 := by
  have hBridge1 : q11EdgeS002G003082E0LogY = N3.frac (-307607111193) (1891416144359) := rfl
  have hInt2 : (1891416144359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1891416144359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3577455031141865527520881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-307607111193 : Int) * (-307607111193 : Int) * (3577455031141865527520881 : Int) = (94622134856502665883249 : Int) * 1891416144359 * 1891416144359 := rfl
  have hBridge6 : (q11EdgeS002G003082E0LogY * q11EdgeS002G003082E0LogY) = N3.frac (94622134856502665883249) (3577455031141865527520881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082E0LogY ^ 2) = (q11EdgeS002G003082E0LogY * q11EdgeS002G003082E0LogY) := pow_two q11EdgeS002G003082E0LogY
  have hBridge8 : (q11EdgeS002G003082E0LogY ^ 2) = N3.frac (94622134856502665883249) (3577455031141865527520881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082E0LogH1 = N3.frac (9154366530126163056088939569455837959248314435472054010186173473110164531099104994393954705099504727) (27025931871180383083579892585619429667956486637194478720355870155362512431460651886478087031924356965) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082E0LogH2 = N3.frac (513349134382520743613211893362851712702301191964775852215546690517178978976) (2518171124064336567092796499110877878704544240978252046985202282332977681255) := rfl
  have hInt19 : (3577455031141865527520881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2518171124064336567092796499110877878704544240978252046985202282332977681255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9008643957060127694526630861873143222652162212398159573451956718454170810486883962159362343974785655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94622134856502665883249 : Int) * (513349134382520743613211893362851712702301191964775852215546690517178978976 : Int) * (9008643957060127694526630861873143222652162212398159573451956718454170810486883962159362343974785655 : Int) = (48574191022011787187436235860898245532050741024631478911405584885331240204073677411530787041573024 : Int) * 3577455031141865527520881 * 2518171124064336567092796499110877878704544240978252046985202282332977681255 := rfl
  have hBridge23 : ((q11EdgeS002G003082E0LogY ^ 2) * q11EdgeS002G003082E0LogH2) = N3.frac (48574191022011787187436235860898245532050741024631478911405584885331240204073677411530787041573024) (9008643957060127694526630861873143222652162212398159573451956718454170810486883962159362343974785655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9008643957060127694526630861873143222652162212398159573451956718454170810486883962159362343974785655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (27025931871180383083579892585619429667956486637194478720355870155362512431460651886478087031924356965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9008643957060127694526630861873143222652162212398159573451956718454170810486883962159362343974785655 + (48574191022011787187436235860898245532050741024631478911405584885331240204073677411530787041573024 : Int) * 3) * (27025931871180383083579892585619429667956486637194478720355870155362512431460651886478087031924356965 : Int) = (9154366530126163056088939569455837959248314435472054010186173473110164531099104994393954705099504727 : Int) * 3 * 9008643957060127694526630861873143222652162212398159573451956718454170810486883962159362343974785655 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G003082E0LogY ^ 2) * q11EdgeS002G003082E0LogH2)) = N3.frac (9154366530126163056088939569455837959248314435472054010186173473110164531099104994393954705099504727) (27025931871180383083579892585619429667956486637194478720355870155362512431460651886478087031924356965) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27025931871180383083579892585619429667956486637194478720355870155362512431460651886478087031924356965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27025931871180383083579892585619429667956486637194478720355870155362512431460651886478087031924356965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9154366530126163056088939569455837959248314435472054010186173473110164531099104994393954705099504727 : Int) * 27025931871180383083579892585619429667956486637194478720355870155362512431460651886478087031924356965 = (9154366530126163056088939569455837959248314435472054010186173473110164531099104994393954705099504727 : Int) * 27025931871180383083579892585619429667956486637194478720355870155362512431460651886478087031924356965 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G003082E0LogY ^ 2) * q11EdgeS002G003082E0LogH2)) = q11EdgeS002G003082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082E0LogY ^ 2) 1 4 q11EdgeS002G003082E0LogH2 q11EdgeS002G003082E0LogH1 q11EdgeS002G003082E0LogH2_exact hBridge32
theorem q11EdgeS002G003082E0LogH0_exact : hsum (q11EdgeS002G003082E0LogY ^ 2) 0 6 = q11EdgeS002G003082E0LogH0 := by
  have hBridge1 : q11EdgeS002G003082E0LogY = N3.frac (-307607111193) (1891416144359) := rfl
  have hInt2 : (1891416144359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1891416144359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3577455031141865527520881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-307607111193 : Int) * (-307607111193 : Int) * (3577455031141865527520881 : Int) = (94622134856502665883249 : Int) * 1891416144359 * 1891416144359 := rfl
  have hBridge6 : (q11EdgeS002G003082E0LogY * q11EdgeS002G003082E0LogY) = N3.frac (94622134856502665883249) (3577455031141865527520881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082E0LogY ^ 2) = (q11EdgeS002G003082E0LogY * q11EdgeS002G003082E0LogY) := pow_two q11EdgeS002G003082E0LogY
  have hBridge8 : (q11EdgeS002G003082E0LogY ^ 2) = N3.frac (94622134856502665883249) (3577455031141865527520881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082E0LogH0 = N3.frac (32516753882730335209211039827020386588018240598654596312834472593263655495846169482611607823567301237835952165810555480301396) (32228018647950517817502858599356694182067354550163258586096148346302146714733570824783090307021354080631849363750545511762055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082E0LogH1 = N3.frac (9154366530126163056088939569455837959248314435472054010186173473110164531099104994393954705099504727) (27025931871180383083579892585619429667956486637194478720355870155362512431460651886478087031924356965) := rfl
  have hInt19 : (3577455031141865527520881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27025931871180383083579892585619429667956486637194478720355870155362512431460651886478087031924356965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32228018647950517817502858599356694182067354550163258586096148346302146714733570824783090307021354080631849363750545511762055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94622134856502665883249 : Int) * (9154366530126163056088939569455837959248314435472054010186173473110164531099104994393954705099504727 : Int) * (32228018647950517817502858599356694182067354550163258586096148346302146714733570824783090307021354080631849363750545511762055 : Int) = (288735234779817391708181227663692405950886048491337726738324246961508781112598657828517516545947157204102802060009968539341 : Int) * 3577455031141865527520881 * 27025931871180383083579892585619429667956486637194478720355870155362512431460651886478087031924356965 := rfl
  have hBridge23 : ((q11EdgeS002G003082E0LogY ^ 2) * q11EdgeS002G003082E0LogH1) = N3.frac (288735234779817391708181227663692405950886048491337726738324246961508781112598657828517516545947157204102802060009968539341) (32228018647950517817502858599356694182067354550163258586096148346302146714733570824783090307021354080631849363750545511762055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32228018647950517817502858599356694182067354550163258586096148346302146714733570824783090307021354080631849363750545511762055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32228018647950517817502858599356694182067354550163258586096148346302146714733570824783090307021354080631849363750545511762055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 32228018647950517817502858599356694182067354550163258586096148346302146714733570824783090307021354080631849363750545511762055 + (288735234779817391708181227663692405950886048491337726738324246961508781112598657828517516545947157204102802060009968539341 : Int) * 1) * (32228018647950517817502858599356694182067354550163258586096148346302146714733570824783090307021354080631849363750545511762055 : Int) = (32516753882730335209211039827020386588018240598654596312834472593263655495846169482611607823567301237835952165810555480301396 : Int) * 1 * 32228018647950517817502858599356694182067354550163258586096148346302146714733570824783090307021354080631849363750545511762055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G003082E0LogY ^ 2) * q11EdgeS002G003082E0LogH1)) = N3.frac (32516753882730335209211039827020386588018240598654596312834472593263655495846169482611607823567301237835952165810555480301396) (32228018647950517817502858599356694182067354550163258586096148346302146714733570824783090307021354080631849363750545511762055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32228018647950517817502858599356694182067354550163258586096148346302146714733570824783090307021354080631849363750545511762055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32228018647950517817502858599356694182067354550163258586096148346302146714733570824783090307021354080631849363750545511762055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32516753882730335209211039827020386588018240598654596312834472593263655495846169482611607823567301237835952165810555480301396 : Int) * 32228018647950517817502858599356694182067354550163258586096148346302146714733570824783090307021354080631849363750545511762055 = (32516753882730335209211039827020386588018240598654596312834472593263655495846169482611607823567301237835952165810555480301396 : Int) * 32228018647950517817502858599356694182067354550163258586096148346302146714733570824783090307021354080631849363750545511762055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G003082E0LogY ^ 2) * q11EdgeS002G003082E0LogH1)) = q11EdgeS002G003082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082E0LogY ^ 2) 0 5 q11EdgeS002G003082E0LogH1 q11EdgeS002G003082E0LogH0 q11EdgeS002G003082E0LogH1_exact hBridge32
theorem q11EdgeS002G003082E0LogP0_exact : (q11EdgeS002G003082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G003082E0LogP0 := by
  have hBridge1 : q11EdgeS002G003082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G003082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G003082E0LogP1_exact : (q11EdgeS002G003082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G003082E0LogP1 := by
  have hBridge1 : q11EdgeS002G003082E0LogP1 = N3.frac (94622134856502665883249) (3577455031141865527520881) := rfl
  have hBridge2 : q11EdgeS002G003082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G003082E0LogY = N3.frac (-307607111193) (1891416144359) := rfl
  have hInt4 : (1891416144359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1891416144359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3577455031141865527520881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-307607111193 : Int) * (-307607111193 : Int) * (3577455031141865527520881 : Int) = (94622134856502665883249 : Int) * 1891416144359 * 1891416144359 := rfl
  have hBridge8 : (q11EdgeS002G003082E0LogY * q11EdgeS002G003082E0LogY) = N3.frac (94622134856502665883249) (3577455031141865527520881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082E0LogY ^ 2) = (q11EdgeS002G003082E0LogY * q11EdgeS002G003082E0LogY) := pow_two q11EdgeS002G003082E0LogY
  have hBridge10 : (q11EdgeS002G003082E0LogY ^ 2) = N3.frac (94622134856502665883249) (3577455031141865527520881) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3577455031141865527520881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3577455031141865527520881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (94622134856502665883249 : Int) * (3577455031141865527520881 : Int) = (94622134856502665883249 : Int) * 1 * 3577455031141865527520881 := rfl
  have hBridge15 : (q11EdgeS002G003082E0LogP0 * (q11EdgeS002G003082E0LogY ^ 2)) = N3.frac (94622134856502665883249) (3577455031141865527520881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3577455031141865527520881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3577455031141865527520881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (94622134856502665883249 : Int) * 3577455031141865527520881 = (94622134856502665883249 : Int) * 3577455031141865527520881 := rfl
  have hBridge19 : (q11EdgeS002G003082E0LogP0 * (q11EdgeS002G003082E0LogY ^ 2)) = q11EdgeS002G003082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082E0LogY ^ 2) 0 q11EdgeS002G003082E0LogP0 q11EdgeS002G003082E0LogP1 q11EdgeS002G003082E0LogP0_exact hBridge19
theorem q11EdgeS002G003082E0LogP2_exact : (q11EdgeS002G003082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G003082E0LogP2 := by
  have hBridge1 : q11EdgeS002G003082E0LogP2 = N3.frac (8953348404802176778720847131844470497298796001) (12798184499842246051330215209903399844409891016161) := rfl
  have hBridge2 : q11EdgeS002G003082E0LogP1 = N3.frac (94622134856502665883249) (3577455031141865527520881) := rfl
  have hBridge3 : q11EdgeS002G003082E0LogY = N3.frac (-307607111193) (1891416144359) := rfl
  have hInt4 : (1891416144359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1891416144359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3577455031141865527520881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-307607111193 : Int) * (-307607111193 : Int) * (3577455031141865527520881 : Int) = (94622134856502665883249 : Int) * 1891416144359 * 1891416144359 := rfl
  have hBridge8 : (q11EdgeS002G003082E0LogY * q11EdgeS002G003082E0LogY) = N3.frac (94622134856502665883249) (3577455031141865527520881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082E0LogY ^ 2) = (q11EdgeS002G003082E0LogY * q11EdgeS002G003082E0LogY) := pow_two q11EdgeS002G003082E0LogY
  have hBridge10 : (q11EdgeS002G003082E0LogY ^ 2) = N3.frac (94622134856502665883249) (3577455031141865527520881) := hBridge9.trans hBridge8
  have hInt11 : (3577455031141865527520881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3577455031141865527520881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12798184499842246051330215209903399844409891016161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (94622134856502665883249 : Int) * (94622134856502665883249 : Int) * (12798184499842246051330215209903399844409891016161 : Int) = (8953348404802176778720847131844470497298796001 : Int) * 3577455031141865527520881 * 3577455031141865527520881 := rfl
  have hBridge15 : (q11EdgeS002G003082E0LogP1 * (q11EdgeS002G003082E0LogY ^ 2)) = N3.frac (8953348404802176778720847131844470497298796001) (12798184499842246051330215209903399844409891016161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12798184499842246051330215209903399844409891016161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12798184499842246051330215209903399844409891016161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8953348404802176778720847131844470497298796001 : Int) * 12798184499842246051330215209903399844409891016161 = (8953348404802176778720847131844470497298796001 : Int) * 12798184499842246051330215209903399844409891016161 := rfl
  have hBridge19 : (q11EdgeS002G003082E0LogP1 * (q11EdgeS002G003082E0LogY ^ 2)) = q11EdgeS002G003082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082E0LogY ^ 2) 1 q11EdgeS002G003082E0LogP1 q11EdgeS002G003082E0LogP2 q11EdgeS002G003082E0LogP1_exact hBridge19
theorem q11EdgeS002G003082E0LogP3_exact : (q11EdgeS002G003082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G003082E0LogP3 := by
  have hBridge1 : q11EdgeS002G003082E0LogP3 = N3.frac (847184940176444591942411579871541851665258168050076932416506934087249) (45784929528442483038050845438379597794628077108695491763367314224235957841) := rfl
  have hBridge2 : q11EdgeS002G003082E0LogP2 = N3.frac (8953348404802176778720847131844470497298796001) (12798184499842246051330215209903399844409891016161) := rfl
  have hBridge3 : q11EdgeS002G003082E0LogY = N3.frac (-307607111193) (1891416144359) := rfl
  have hInt4 : (1891416144359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1891416144359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3577455031141865527520881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-307607111193 : Int) * (-307607111193 : Int) * (3577455031141865527520881 : Int) = (94622134856502665883249 : Int) * 1891416144359 * 1891416144359 := rfl
  have hBridge8 : (q11EdgeS002G003082E0LogY * q11EdgeS002G003082E0LogY) = N3.frac (94622134856502665883249) (3577455031141865527520881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082E0LogY ^ 2) = (q11EdgeS002G003082E0LogY * q11EdgeS002G003082E0LogY) := pow_two q11EdgeS002G003082E0LogY
  have hBridge10 : (q11EdgeS002G003082E0LogY ^ 2) = N3.frac (94622134856502665883249) (3577455031141865527520881) := hBridge9.trans hBridge8
  have hInt11 : (12798184499842246051330215209903399844409891016161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3577455031141865527520881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45784929528442483038050845438379597794628077108695491763367314224235957841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8953348404802176778720847131844470497298796001 : Int) * (94622134856502665883249 : Int) * (45784929528442483038050845438379597794628077108695491763367314224235957841 : Int) = (847184940176444591942411579871541851665258168050076932416506934087249 : Int) * 12798184499842246051330215209903399844409891016161 * 3577455031141865527520881 := rfl
  have hBridge15 : (q11EdgeS002G003082E0LogP2 * (q11EdgeS002G003082E0LogY ^ 2)) = N3.frac (847184940176444591942411579871541851665258168050076932416506934087249) (45784929528442483038050845438379597794628077108695491763367314224235957841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45784929528442483038050845438379597794628077108695491763367314224235957841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45784929528442483038050845438379597794628077108695491763367314224235957841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (847184940176444591942411579871541851665258168050076932416506934087249 : Int) * 45784929528442483038050845438379597794628077108695491763367314224235957841 = (847184940176444591942411579871541851665258168050076932416506934087249 : Int) * 45784929528442483038050845438379597794628077108695491763367314224235957841 := rfl
  have hBridge19 : (q11EdgeS002G003082E0LogP2 * (q11EdgeS002G003082E0LogY ^ 2)) = q11EdgeS002G003082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082E0LogY ^ 2) 2 q11EdgeS002G003082E0LogP2 q11EdgeS002G003082E0LogP3 q11EdgeS002G003082E0LogP2_exact hBridge19
theorem q11EdgeS002G003082E0LogP4_exact : (q11EdgeS002G003082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G003082E0LogP4 := by
  have hBridge1 : q11EdgeS002G003082E0LogP4 = N3.frac (80162447657773683579615803243174289950257220642116675998820020670958322086021444044213592001) (163793526492002321718666015670420785866402949316330174062762849426439469281579708402897497163177921) := rfl
  have hBridge2 : q11EdgeS002G003082E0LogP3 = N3.frac (847184940176444591942411579871541851665258168050076932416506934087249) (45784929528442483038050845438379597794628077108695491763367314224235957841) := rfl
  have hBridge3 : q11EdgeS002G003082E0LogY = N3.frac (-307607111193) (1891416144359) := rfl
  have hInt4 : (1891416144359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1891416144359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3577455031141865527520881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-307607111193 : Int) * (-307607111193 : Int) * (3577455031141865527520881 : Int) = (94622134856502665883249 : Int) * 1891416144359 * 1891416144359 := rfl
  have hBridge8 : (q11EdgeS002G003082E0LogY * q11EdgeS002G003082E0LogY) = N3.frac (94622134856502665883249) (3577455031141865527520881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082E0LogY ^ 2) = (q11EdgeS002G003082E0LogY * q11EdgeS002G003082E0LogY) := pow_two q11EdgeS002G003082E0LogY
  have hBridge10 : (q11EdgeS002G003082E0LogY ^ 2) = N3.frac (94622134856502665883249) (3577455031141865527520881) := hBridge9.trans hBridge8
  have hInt11 : (45784929528442483038050845438379597794628077108695491763367314224235957841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3577455031141865527520881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (163793526492002321718666015670420785866402949316330174062762849426439469281579708402897497163177921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (847184940176444591942411579871541851665258168050076932416506934087249 : Int) * (94622134856502665883249 : Int) * (163793526492002321718666015670420785866402949316330174062762849426439469281579708402897497163177921 : Int) = (80162447657773683579615803243174289950257220642116675998820020670958322086021444044213592001 : Int) * 45784929528442483038050845438379597794628077108695491763367314224235957841 * 3577455031141865527520881 := rfl
  have hBridge15 : (q11EdgeS002G003082E0LogP3 * (q11EdgeS002G003082E0LogY ^ 2)) = N3.frac (80162447657773683579615803243174289950257220642116675998820020670958322086021444044213592001) (163793526492002321718666015670420785866402949316330174062762849426439469281579708402897497163177921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (163793526492002321718666015670420785866402949316330174062762849426439469281579708402897497163177921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (163793526492002321718666015670420785866402949316330174062762849426439469281579708402897497163177921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (80162447657773683579615803243174289950257220642116675998820020670958322086021444044213592001 : Int) * 163793526492002321718666015670420785866402949316330174062762849426439469281579708402897497163177921 = (80162447657773683579615803243174289950257220642116675998820020670958322086021444044213592001 : Int) * 163793526492002321718666015670420785866402949316330174062762849426439469281579708402897497163177921 := rfl
  have hBridge19 : (q11EdgeS002G003082E0LogP3 * (q11EdgeS002G003082E0LogY ^ 2)) = q11EdgeS002G003082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082E0LogY ^ 2) 3 q11EdgeS002G003082E0LogP3 q11EdgeS002G003082E0LogP4 q11EdgeS002G003082E0LogP3_exact hBridge19
theorem q11EdgeS002G003082E0LogP5_exact : (q11EdgeS002G003082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G003082E0LogP5 := by
  have hBridge1 : q11EdgeS002G003082E0LogP5 = N3.frac (7585141932701197751953575887081895650934593066674405499735615946669984780151356013434073522113623942686793586291249) (585963975417282142136415610897394439673951900912059247019929969932766303904246742268783460127660983284215442977282645668401) := rfl
  have hBridge2 : q11EdgeS002G003082E0LogP4 = N3.frac (80162447657773683579615803243174289950257220642116675998820020670958322086021444044213592001) (163793526492002321718666015670420785866402949316330174062762849426439469281579708402897497163177921) := rfl
  have hBridge3 : q11EdgeS002G003082E0LogY = N3.frac (-307607111193) (1891416144359) := rfl
  have hInt4 : (1891416144359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1891416144359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3577455031141865527520881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-307607111193 : Int) * (-307607111193 : Int) * (3577455031141865527520881 : Int) = (94622134856502665883249 : Int) * 1891416144359 * 1891416144359 := rfl
  have hBridge8 : (q11EdgeS002G003082E0LogY * q11EdgeS002G003082E0LogY) = N3.frac (94622134856502665883249) (3577455031141865527520881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082E0LogY ^ 2) = (q11EdgeS002G003082E0LogY * q11EdgeS002G003082E0LogY) := pow_two q11EdgeS002G003082E0LogY
  have hBridge10 : (q11EdgeS002G003082E0LogY ^ 2) = N3.frac (94622134856502665883249) (3577455031141865527520881) := hBridge9.trans hBridge8
  have hInt11 : (163793526492002321718666015670420785866402949316330174062762849426439469281579708402897497163177921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3577455031141865527520881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (585963975417282142136415610897394439673951900912059247019929969932766303904246742268783460127660983284215442977282645668401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (80162447657773683579615803243174289950257220642116675998820020670958322086021444044213592001 : Int) * (94622134856502665883249 : Int) * (585963975417282142136415610897394439673951900912059247019929969932766303904246742268783460127660983284215442977282645668401 : Int) = (7585141932701197751953575887081895650934593066674405499735615946669984780151356013434073522113623942686793586291249 : Int) * 163793526492002321718666015670420785866402949316330174062762849426439469281579708402897497163177921 * 3577455031141865527520881 := rfl
  have hBridge15 : (q11EdgeS002G003082E0LogP4 * (q11EdgeS002G003082E0LogY ^ 2)) = N3.frac (7585141932701197751953575887081895650934593066674405499735615946669984780151356013434073522113623942686793586291249) (585963975417282142136415610897394439673951900912059247019929969932766303904246742268783460127660983284215442977282645668401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (585963975417282142136415610897394439673951900912059247019929969932766303904246742268783460127660983284215442977282645668401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (585963975417282142136415610897394439673951900912059247019929969932766303904246742268783460127660983284215442977282645668401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7585141932701197751953575887081895650934593066674405499735615946669984780151356013434073522113623942686793586291249 : Int) * 585963975417282142136415610897394439673951900912059247019929969932766303904246742268783460127660983284215442977282645668401 = (7585141932701197751953575887081895650934593066674405499735615946669984780151356013434073522113623942686793586291249 : Int) * 585963975417282142136415610897394439673951900912059247019929969932766303904246742268783460127660983284215442977282645668401 := rfl
  have hBridge19 : (q11EdgeS002G003082E0LogP4 * (q11EdgeS002G003082E0LogY ^ 2)) = q11EdgeS002G003082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082E0LogY ^ 2) 4 q11EdgeS002G003082E0LogP4 q11EdgeS002G003082E0LogP5 q11EdgeS002G003082E0LogP4_exact hBridge19
theorem q11EdgeS002G003082E0LogP6_exact : (q11EdgeS002G003082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G003082E0LogP6 := by
  have hBridge1 : q11EdgeS002G003082E0LogP6 = N3.frac (717722322861766002107245569523278916037376937356922485655799806039657990620765037974257620929252108936405446804773326622895982976744388001) (2096259771924444412213182392993023009012149332500920449548869034036333422984116639334587110457230775492123749532683014688987590884582936870729381281) := rfl
  have hBridge2 : q11EdgeS002G003082E0LogP5 = N3.frac (7585141932701197751953575887081895650934593066674405499735615946669984780151356013434073522113623942686793586291249) (585963975417282142136415610897394439673951900912059247019929969932766303904246742268783460127660983284215442977282645668401) := rfl
  have hBridge3 : q11EdgeS002G003082E0LogY = N3.frac (-307607111193) (1891416144359) := rfl
  have hInt4 : (1891416144359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1891416144359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3577455031141865527520881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-307607111193 : Int) * (-307607111193 : Int) * (3577455031141865527520881 : Int) = (94622134856502665883249 : Int) * 1891416144359 * 1891416144359 := rfl
  have hBridge8 : (q11EdgeS002G003082E0LogY * q11EdgeS002G003082E0LogY) = N3.frac (94622134856502665883249) (3577455031141865527520881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082E0LogY ^ 2) = (q11EdgeS002G003082E0LogY * q11EdgeS002G003082E0LogY) := pow_two q11EdgeS002G003082E0LogY
  have hBridge10 : (q11EdgeS002G003082E0LogY ^ 2) = N3.frac (94622134856502665883249) (3577455031141865527520881) := hBridge9.trans hBridge8
  have hInt11 : (585963975417282142136415610897394439673951900912059247019929969932766303904246742268783460127660983284215442977282645668401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3577455031141865527520881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2096259771924444412213182392993023009012149332500920449548869034036333422984116639334587110457230775492123749532683014688987590884582936870729381281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7585141932701197751953575887081895650934593066674405499735615946669984780151356013434073522113623942686793586291249 : Int) * (94622134856502665883249 : Int) * (2096259771924444412213182392993023009012149332500920449548869034036333422984116639334587110457230775492123749532683014688987590884582936870729381281 : Int) = (717722322861766002107245569523278916037376937356922485655799806039657990620765037974257620929252108936405446804773326622895982976744388001 : Int) * 585963975417282142136415610897394439673951900912059247019929969932766303904246742268783460127660983284215442977282645668401 * 3577455031141865527520881 := rfl
  have hBridge15 : (q11EdgeS002G003082E0LogP5 * (q11EdgeS002G003082E0LogY ^ 2)) = N3.frac (717722322861766002107245569523278916037376937356922485655799806039657990620765037974257620929252108936405446804773326622895982976744388001) (2096259771924444412213182392993023009012149332500920449548869034036333422984116639334587110457230775492123749532683014688987590884582936870729381281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2096259771924444412213182392993023009012149332500920449548869034036333422984116639334587110457230775492123749532683014688987590884582936870729381281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2096259771924444412213182392993023009012149332500920449548869034036333422984116639334587110457230775492123749532683014688987590884582936870729381281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (717722322861766002107245569523278916037376937356922485655799806039657990620765037974257620929252108936405446804773326622895982976744388001 : Int) * 2096259771924444412213182392993023009012149332500920449548869034036333422984116639334587110457230775492123749532683014688987590884582936870729381281 = (717722322861766002107245569523278916037376937356922485655799806039657990620765037974257620929252108936405446804773326622895982976744388001 : Int) * 2096259771924444412213182392993023009012149332500920449548869034036333422984116639334587110457230775492123749532683014688987590884582936870729381281 := rfl
  have hBridge19 : (q11EdgeS002G003082E0LogP5 * (q11EdgeS002G003082E0LogY ^ 2)) = q11EdgeS002G003082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082E0LogY ^ 2) 5 q11EdgeS002G003082E0LogP5 q11EdgeS002G003082E0LogP6 q11EdgeS002G003082E0LogP5_exact hBridge19
def q11EdgeS002G003082E0LogPositive : QI := ⟨((1925531811659 : Rat) / 1099511627776), ((1925531811913 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G003082E0LogPositive_exact : logPos q11EdgeS002G003082E0LogArgument q11EdgeS002G003082E0LogK = q11EdgeS002G003082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G003082E0LogArgument q11EdgeS002G003082E0LogK q11EdgeS002G003082E0LogDown q11EdgeS002G003082E0LogUp q11EdgeS002G003082E0LogY q11EdgeS002G003082E0LogH0 q11EdgeS002G003082E0LogP6 q11EdgeS002G003082E0LogPositive
    q11EdgeS002G003082E0LogDown_exact q11EdgeS002G003082E0LogUp_exact q11EdgeS002G003082E0LogY_exact q11EdgeS002G003082E0LogH0_exact q11EdgeS002G003082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082E0LogDown = N3.frac (791904516583) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G003082E0LogUp = N3.frac (98988064573) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G003082E0LogY = N3.frac (-307607111193) (1891416144359) := rfl
  have hBridge7 : q11EdgeS002G003082E0LogH0 = N3.frac (32516753882730335209211039827020386588018240598654596312834472593263655495846169482611607823567301237835952165810555480301396) (32228018647950517817502858599356694182067354550163258586096148346302146714733570824783090307021354080631849363750545511762055) := rfl
  have hBridge8 : q11EdgeS002G003082E0LogP6 = N3.frac (717722322861766002107245569523278916037376937356922485655799806039657990620765037974257620929252108936405446804773326622895982976744388001) (2096259771924444412213182392993023009012149332500920449548869034036333422984116639334587110457230775492123749532683014688987590884582936870729381281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (791904516583 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 791904516582 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G003082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1891416144359 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1891416144358 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-307607111193 : Int) * 1 < (0 : Int) * 1891416144359 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 307607111192 rfl
  have hBridge16 : q11EdgeS002G003082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G003082E0LogY) = N3.frac (307607111193) (1891416144359) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-307607111193) (1891416144359))
  have hInt18 : (1891416144359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (32228018647950517817502858599356694182067354550163258586096148346302146714733570824783090307021354080631849363750545511762055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (60956594771436520607798788417456005627602122902912825408897478750823300254426109187351484231007235081068023722120744091339938552338497745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-307607111193 : Int) * (32516753882730335209211039827020386588018240598654596312834472593263655495846169482611607823567301237835952165810555480301396 : Int) * (60956594771436520607798788417456005627602122902912825408897478750823300254426109187351484231007235081068023722120744091339938552338497745 : Int) = (-10002384727240444705133943245873411543058372817342571294202601423999564338876398205660832127816575557785930276561516712602167040525125428 : Int) * 1891416144359 * 32228018647950517817502858599356694182067354550163258586096148346302146714733570824783090307021354080631849363750545511762055 := rfl
  have hBridge22 : (q11EdgeS002G003082E0LogY * q11EdgeS002G003082E0LogH0) = N3.frac (-10002384727240444705133943245873411543058372817342571294202601423999564338876398205660832127816575557785930276561516712602167040525125428) (60956594771436520607798788417456005627602122902912825408897478750823300254426109187351484231007235081068023722120744091339938552338497745) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (60956594771436520607798788417456005627602122902912825408897478750823300254426109187351484231007235081068023722120744091339938552338497745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60956594771436520607798788417456005627602122902912825408897478750823300254426109187351484231007235081068023722120744091339938552338497745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-10002384727240444705133943245873411543058372817342571294202601423999564338876398205660832127816575557785930276561516712602167040525125428 : Int) * (60956594771436520607798788417456005627602122902912825408897478750823300254426109187351484231007235081068023722120744091339938552338497745 : Int) = (-20004769454480889410267886491746823086116745634685142588405202847999128677752796411321664255633151115571860553123033425204334081050250856 : Int) * 1 * 60956594771436520607798788417456005627602122902912825408897478750823300254426109187351484231007235081068023722120744091339938552338497745 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G003082E0LogY * q11EdgeS002G003082E0LogH0)) = N3.frac (-20004769454480889410267886491746823086116745634685142588405202847999128677752796411321664255633151115571860553123033425204334081050250856) (60956594771436520607798788417456005627602122902912825408897478750823300254426109187351484231007235081068023722120744091339938552338497745) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1891416144359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2096259771924444412213182392993023009012149332500920449548869034036333422984116639334587110457230775492123749532683014688987590884582936870729381281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3964899575388209367611479491708088677693531999866426443504298849306050502017982566067761351814234282953588253113601535699573470688113952631795667146606648343879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (307607111193 : Int) * (717722322861766002107245569523278916037376937356922485655799806039657990620765037974257620929252108936405446804773326622895982976744388001 : Int) * (3964899575388209367611479491708088677693531999866426443504298849306050502017982566067761351814234282953588253113601535699573470688113952631795667146606648343879 : Int) = (220776490374237500578550560215303869527461918513604650573405558461788908488572622130874331472812097459930619241006755245649671815200446092962341995193 : Int) * 1891416144359 * 2096259771924444412213182392993023009012149332500920449548869034036333422984116639334587110457230775492123749532683014688987590884582936870729381281 := rfl
  have hBridge32 : ((-q11EdgeS002G003082E0LogY) * q11EdgeS002G003082E0LogP6) = N3.frac (220776490374237500578550560215303869527461918513604650573405558461788908488572622130874331472812097459930619241006755245649671815200446092962341995193) (3964899575388209367611479491708088677693531999866426443504298849306050502017982566067761351814234282953588253113601535699573470688113952631795667146606648343879) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1891416144359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1891416144359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3577455031141865527520881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-307607111193 : Int) * (-307607111193 : Int) * (3577455031141865527520881 : Int) = (94622134856502665883249 : Int) * 1891416144359 * 1891416144359 := rfl
  have hBridge37 : (q11EdgeS002G003082E0LogY * q11EdgeS002G003082E0LogY) = N3.frac (94622134856502665883249) (3577455031141865527520881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G003082E0LogY ^ 2) = (q11EdgeS002G003082E0LogY * q11EdgeS002G003082E0LogY) := pow_two q11EdgeS002G003082E0LogY
  have hBridge39 : (q11EdgeS002G003082E0LogY ^ 2) = N3.frac (94622134856502665883249) (3577455031141865527520881) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3577455031141865527520881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3577455031141865527520881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3577455031141865527520881 - (94622134856502665883249 : Int) * 1) * (3577455031141865527520881 : Int) = (3482832896285362861637632 : Int) * 1 * 3577455031141865527520881 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G003082E0LogY ^ 2)) = N3.frac (3482832896285362861637632) (3577455031141865527520881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3964899575388209367611479491708088677693531999866426443504298849306050502017982566067761351814234282953588253113601535699573470688113952631795667146606648343879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3577455031141865527520881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3860029700281735699423385027037947085743721171080431867200014836507908496228148780289192752960154453826451835285986071081603224218909857433029075926544535257088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3482832896285362861637632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (220776490374237500578550560215303869527461918513604650573405558461788908488572622130874331472812097459930619241006755245649671815200446092962341995193 : Int) * 3577455031141865527520881 * (3860029700281735699423385027037947085743721171080431867200014836507908496228148780289192752960154453826451835285986071081603224218909857433029075926544535257088 : Int) = (220776490374237500578550560215303869527461918513604650573405558461788908488572622130874331472812097459930619241006755245649671815200446092962341995193 : Int) * 3964899575388209367611479491708088677693531999866426443504298849306050502017982566067761351814234282953588253113601535699573470688113952631795667146606648343879 * (3482832896285362861637632 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G003082E0LogY) * q11EdgeS002G003082E0LogP6) / ((1 : Rat) - (q11EdgeS002G003082E0LogY ^ 2))) = N3.frac (220776490374237500578550560215303869527461918513604650573405558461788908488572622130874331472812097459930619241006755245649671815200446092962341995193) (3860029700281735699423385027037947085743721171080431867200014836507908496228148780289192752960154453826451835285986071081603224218909857433029075926544535257088) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3860029700281735699423385027037947085743721171080431867200014836507908496228148780289192752960154453826451835285986071081603224218909857433029075926544535257088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1930014850140867849711692513518973542871860585540215933600007418253954248114074390144596376480077226913225917642993035540801612109454928716514537963272267628544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (220776490374237500578550560215303869527461918513604650573405558461788908488572622130874331472812097459930619241006755245649671815200446092962341995193 : Int) * (1930014850140867849711692513518973542871860585540215933600007418253954248114074390144596376480077226913225917642993035540801612109454928716514537963272267628544 : Int) = (220776490374237500578550560215303869527461918513604650573405558461788908488572622130874331472812097459930619241006755245649671815200446092962341995193 : Int) * 1 * 3860029700281735699423385027037947085743721171080431867200014836507908496228148780289192752960154453826451835285986071081603224218909857433029075926544535257088 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G003082E0LogY) * q11EdgeS002G003082E0LogP6) / ((1 : Rat) - (q11EdgeS002G003082E0LogY ^ 2)))) = N3.frac (220776490374237500578550560215303869527461918513604650573405558461788908488572622130874331472812097459930619241006755245649671815200446092962341995193) (1930014850140867849711692513518973542871860585540215933600007418253954248114074390144596376480077226913225917642993035540801612109454928716514537963272267628544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS002G003082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G003082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G003082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G003082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((98988064573 : Int) * 1099511627776 - (791904516583 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G003082E0LogUp - q11EdgeS002G003082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (791904516583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (791904516583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (791904516583 : Int) = (1 : Int) * 1099511627776 * (791904516583 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G003082E0LogUp - q11EdgeS002G003082E0LogDown) / q11EdgeS002G003082E0LogDown) = N3.frac (1) (791904516583) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (60956594771436520607798788417456005627602122902912825408897478750823300254426109187351484231007235081068023722120744091339938552338497745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1930014850140867849711692513518973542871860585540215933600007418253954248114074390144596376480077226913225917642993035540801612109454928716514537963272267628544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (106150816757747731734143088243543544857952332204711876348000408003967483646274091457952800706404247480227425470364616954744088666020021079408299587979974719569920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-20004769454480889410267886491746823086116745634685142588405202847999128677752796411321664255633151115571860553123033425204334081050250856 : Int) * 1930014850140867849711692513518973542871860585540215933600007418253954248114074390144596376480077226913225917642993035540801612109454928716514537963272267628544 - (220776490374237500578550560215303869527461918513604650573405558461788908488572622130874331472812097459930619241006755245649671815200446092962341995193 : Int) * 60956594771436520607798788417456005627602122902912825408897478750823300254426109187351484231007235081068023722120744091339938552338497745) * (106150816757747731734143088243543544857952332204711876348000408003967483646274091457952800706404247480227425470364616954744088666020021079408299587979974719569920 : Int) = (-34836634581478024220258458669114317456829563781993629229107273047697337759965784209225446496560411230037435649183414827888250613850546070974601732014975094642111 : Int) * 60956594771436520607798788417456005627602122902912825408897478750823300254426109187351484231007235081068023722120744091339938552338497745 * 1930014850140867849711692513518973542871860585540215933600007418253954248114074390144596376480077226913225917642993035540801612109454928716514537963272267628544 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G003082E0LogY * q11EdgeS002G003082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G003082E0LogY) * q11EdgeS002G003082E0LogP6) / ((1 : Rat) - (q11EdgeS002G003082E0LogY ^ 2))))) = N3.frac (-34836634581478024220258458669114317456829563781993629229107273047697337759965784209225446496560411230037435649183414827888250613850546070974601732014975094642111) (106150816757747731734143088243543544857952332204711876348000408003967483646274091457952800706404247480227425470364616954744088666020021079408299587979974719569920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G003082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (106150816757747731734143088243543544857952332204711876348000408003967483646274091457952800706404247480227425470364616954744088666020021079408299587979974719569920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (10123330760741017506994541954378466115756257267447650561142006683727978100421342035098342962875771282217733904873334594225319735147478206578092535779950592000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-34836634581478024220258458669114317456829563781993629229107273047697337759965784209225446496560411230037435649183414827888250613850546070974601732014975094642111 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 106150816757747731734143088243543544857952332204711876348000408003967483646274091457952800706404247480227425470364616954744088666020021079408299587979974719569920) * (10123330760741017506994541954378466115756257267447650561142006683727978100421342035098342962875771282217733904873334594225319735147478206578092535779950592000000000000000000000 : Int) = (17728594157011669329771793600283599005632275674663681420181347604155381186527125909420039292671178619725760374788644184836652187472654464307922886245145506438186002495293615217 : Int) * 106150816757747731734143088243543544857952332204711876348000408003967483646274091457952800706404247480227425470364616954744088666020021079408299587979974719569920 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G003082E0LogY * q11EdgeS002G003082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G003082E0LogY) * q11EdgeS002G003082E0LogP6) / ((1 : Rat) - (q11EdgeS002G003082E0LogY ^ 2))))) + ((q11EdgeS002G003082E0LogK : Rat) * L2.lo)) = N3.frac (17728594157011669329771793600283599005632275674663681420181347604155381186527125909420039292671178619725760374788644184836652187472654464307922886245145506438186002495293615217) (10123330760741017506994541954378466115756257267447650561142006683727978100421342035098342962875771282217733904873334594225319735147478206578092535779950592000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (60956594771436520607798788417456005627602122902912825408897478750823300254426109187351484231007235081068023722120744091339938552338497745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1930014850140867849711692513518973542871860585540215933600007418253954248114074390144596376480077226913225917642993035540801612109454928716514537963272267628544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (106150816757747731734143088243543544857952332204711876348000408003967483646274091457952800706404247480227425470364616954744088666020021079408299587979974719569920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-20004769454480889410267886491746823086116745634685142588405202847999128677752796411321664255633151115571860553123033425204334081050250856 : Int) * 1930014850140867849711692513518973542871860585540215933600007418253954248114074390144596376480077226913225917642993035540801612109454928716514537963272267628544 + (220776490374237500578550560215303869527461918513604650573405558461788908488572622130874331472812097459930619241006755245649671815200446092962341995193 : Int) * 60956594771436520607798788417456005627602122902912825408897478750823300254426109187351484231007235081068023722120744091339938552338497745) * (106150816757747731734143088243543544857952332204711876348000408003967483646274091457952800706404247480227425470364616954744088666020021079408299587979974719569920 : Int) = (-34836634557192610279092333605473755833146138133972818192610761484622726329169004275482458062164234768028104928591046711377507536829082171302552661789117475170881 : Int) * 60956594771436520607798788417456005627602122902912825408897478750823300254426109187351484231007235081068023722120744091339938552338497745 * 1930014850140867849711692513518973542871860585540215933600007418253954248114074390144596376480077226913225917642993035540801612109454928716514537963272267628544 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G003082E0LogY * q11EdgeS002G003082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G003082E0LogY) * q11EdgeS002G003082E0LogP6) / ((1 : Rat) - (q11EdgeS002G003082E0LogY ^ 2))))) = N3.frac (-34836634557192610279092333605473755833146138133972818192610761484622726329169004275482458062164234768028104928591046711377507536829082171302552661789117475170881) (106150816757747731734143088243543544857952332204711876348000408003967483646274091457952800706404247480227425470364616954744088666020021079408299587979974719569920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (106150816757747731734143088243543544857952332204711876348000408003967483646274091457952800706404247480227425470364616954744088666020021079408299587979974719569920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (791904516583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (106150816757747731734143088243543544857952332204711876348000408003967483646274091457952800706404247480227425470364616954744088666020021079408299587979974719569920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-34836634557192610279092333605473755833146138133972818192610761484622726329169004275482458062164234768028104928591046711377507536829082171302552661789117475170881 : Int) * 791904516583 + (1 : Int) * 106150816757747731734143088243543544857952332204711876348000408003967483646274091457952800706404247480227425470364616954744088666020021079408299587979974719569920) * (106150816757747731734143088243543544857952332204711876348000408003967483646274091457952800706404247480227425470364616954744088666020021079408299587979974719569920 : Int) = (-34836634557058565309610685246587086603679822798451874539353451702468398009859364079556673169641636490073936207279010323210922813559711151577269624535206564440641 : Int) * 106150816757747731734143088243543544857952332204711876348000408003967483646274091457952800706404247480227425470364616954744088666020021079408299587979974719569920 * 791904516583 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G003082E0LogY * q11EdgeS002G003082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G003082E0LogY) * q11EdgeS002G003082E0LogP6) / ((1 : Rat) - (q11EdgeS002G003082E0LogY ^ 2))))) + ((q11EdgeS002G003082E0LogUp - q11EdgeS002G003082E0LogDown) / q11EdgeS002G003082E0LogDown)) = N3.frac (-34836634557058565309610685246587086603679822798451874539353451702468398009859364079556673169641636490073936207279010323210922813559711151577269624535206564440641) (106150816757747731734143088243543544857952332204711876348000408003967483646274091457952800706404247480227425470364616954744088666020021079408299587979974719569920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G003082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (106150816757747731734143088243543544857952332204711876348000408003967483646274091457952800706404247480227425470364616954744088666020021079408299587979974719569920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (10123330760741017506994541954378466115756257267447650561142006683727978100421342035098342962875771282217733904873334594225319735147478206578092535779950592000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-34836634557058565309610685246587086603679822798451874539353451702468398009859364079556673169641636490073936207279010323210922813559711151577269624535206564440641 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 106150816757747731734143088243543544857952332204711876348000408003967483646274091457952800706404247480227425470364616954744088666020021079408299587979974719569920) * (10123330760741017506994541954378466115756257267447650561142006683727978100421342035098342962875771282217733904873334594225319735147478206578092535779950592000000000000000000000 : Int) = (17728594159340490408164416154376051440968595621741660062104076938208714028319272721256346415651067251006407447010745133849218761254805569259930597033665231612107101086520185743 : Int) * 106150816757747731734143088243543544857952332204711876348000408003967483646274091457952800706404247480227425470364616954744088666020021079408299587979974719569920 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G003082E0LogY * q11EdgeS002G003082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G003082E0LogY) * q11EdgeS002G003082E0LogP6) / ((1 : Rat) - (q11EdgeS002G003082E0LogY ^ 2))))) + ((q11EdgeS002G003082E0LogUp - q11EdgeS002G003082E0LogDown) / q11EdgeS002G003082E0LogDown)) + ((q11EdgeS002G003082E0LogK : Rat) * L2.hi)) = N3.frac (17728594159340490408164416154376051440968595621741660062104076938208714028319272721256346415651067251006407447010745133849218761254805569259930597033665231612107101086520185743) (10123330760741017506994541954378466115756257267447650561142006683727978100421342035098342962875771282217733904873334594225319735147478206578092535779950592000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (10123330760741017506994541954378466115756257267447650561142006683727978100421342035098342962875771282217733904873334594225319735147478206578092535779950592000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1925531811659 : Int) * 10123330760741017506994541954378466115756257267447650561142006683727978100421342035098342962875771282217733904873334594225319735147478206578092535779950592000000000000000000000 ≤ (17728594157011669329771793600283599005632275674663681420181347604155381186527125909420039292671178619725760374788644184836652187472654464307922886245145506438186002495293615217 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3048955050203646419669050708707558078873487713344843672740562378822328974329445263669613689481155254841669490666514047359656881262814467970474378552227400258680646303473467392 rfl
  have hInt115 : (17728594157011669329771793600283599005632275674663681420181347604155381186527125909420039292671178619725760374788644184836652187472654464307922886245145506438186002495293615217 : Int) * 1099511627776 < ((1925531811659 : Int)+1) * 10123330760741017506994541954378466115756257267447650561142006683727978100421342035098342962875771282217733904873334594225319735147478206578092535779950592000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7074375710537371087325491245670908036882769554102806888401444304905649126091896771428729273394616027376064414206820546865662853884663738607618157227723191741319353696526532607 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G003082E0LogY * q11EdgeS002G003082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G003082E0LogY) * q11EdgeS002G003082E0LogP6) / ((1 : Rat) - (q11EdgeS002G003082E0LogY ^ 2))))) + ((q11EdgeS002G003082E0LogK : Rat) * L2.lo))) = N3.frac (1925531811659) 1099511627776 := root129_rdn_cert (1925531811659 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (10123330760741017506994541954378466115756257267447650561142006683727978100421342035098342962875771282217733904873334594225319735147478206578092535779950592000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1925531811913 : Int)-1) * 10123330760741017506994541954378466115756257267447650561142006683727978100421342035098342962875771282217733904873334594225319735147478206578092535779950592000000000000000000000 < (17728594159340490408164416154376051440968595621741660062104076938208714028319272721256346415651067251006407447010745133849218761254805569259930597033665231612107101086520185743 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2412127285258343229812923823448157817786870433311216201457332272447091703436738828069608772491954719245839409114315127133930109529840652101822345686879440888387637767797997567 rfl
  have hInt119 : (17728594159340490408164416154376051440968595621741660062104076938208714028319272721256346415651067251006407447010745133849218761254805569259930597033665231612107101086520185743 : Int) * 1099511627776 ≤ (1925531811913 : Int) * 10123330760741017506994541954378466115756257267447650561142006683727978100421342035098342962875771282217733904873334594225319735147478206578092535779950592000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7711203475482674277181618130930308297969386834136434359684674411280886396984603207028734190383816562971894495759019467091389625617637554476270190093071151111612362232202002432 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G003082E0LogY * q11EdgeS002G003082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G003082E0LogY) * q11EdgeS002G003082E0LogP6) / ((1 : Rat) - (q11EdgeS002G003082E0LogY ^ 2))))) + ((q11EdgeS002G003082E0LogUp - q11EdgeS002G003082E0LogDown) / q11EdgeS002G003082E0LogDown)) + ((q11EdgeS002G003082E0LogK : Rat) * L2.hi))) = N3.frac (1925531811913) 1099511627776 := root129_rup_cert (1925531811913 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G003082E0LogPositive.lo = N3.frac (1925531811659) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G003082E0LogPositive.hi = N3.frac (1925531811913) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1925531811659 : Int) * 1099511627776 = (1925531811659 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G003082E0LogY * q11EdgeS002G003082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G003082E0LogY) * q11EdgeS002G003082E0LogP6) / ((1 : Rat) - (q11EdgeS002G003082E0LogY ^ 2))))) + ((q11EdgeS002G003082E0LogK : Rat) * L2.lo))) = q11EdgeS002G003082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1925531811913 : Int) * 1099511627776 = (1925531811913 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G003082E0LogY * q11EdgeS002G003082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G003082E0LogY) * q11EdgeS002G003082E0LogP6) / ((1 : Rat) - (q11EdgeS002G003082E0LogY ^ 2))))) + ((q11EdgeS002G003082E0LogUp - q11EdgeS002G003082E0LogDown) / q11EdgeS002G003082E0LogDown)) + ((q11EdgeS002G003082E0LogK : Rat) * L2.hi))) = q11EdgeS002G003082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G003082E0LogValue : QI := ⟨((1925531811659 : Rat) / 1099511627776), ((1925531811913 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G003082E0LogValue_exact : logI q11EdgeS002G003082E0LogArgument = q11EdgeS002G003082E0LogValue := by
  refine q11LogI082_exact q11EdgeS002G003082E0LogArgument q11EdgeS002G003082E0LogK q11EdgeS002G003082E0LogPositive q11EdgeS002G003082E0LogValue q11EdgeS002G003082E0LogK_exact q11EdgeS002G003082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082E0LogArgument = N3.frac (9077119329266030320980236832419258878966801) (1575379045110745365820642712480070025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1575379045110745365820642712480070025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1575379045110745365820642712480070024999999 rfl
  have hInt7 : (0 : Int) * 1575379045110745365820642712480070025000000 < (9077119329266030320980236832419258878966801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9077119329266030320980236832419258878966800 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G003082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G003082E0LogPositive.lo = N3.frac (1925531811659) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G003082E0LogPositive.hi = N3.frac (1925531811913) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G003082E0LogValue.lo = N3.frac (1925531811659) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G003082E0LogValue.hi = N3.frac (1925531811913) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1925531811659 : Int) * 1099511627776 = (1925531811659 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G003082E0LogPositive.lo = q11EdgeS002G003082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1925531811913 : Int) * 1099511627776 = (1925531811913 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G003082E0LogPositive.hi = q11EdgeS002G003082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G003082E0AtanMagnitude : Rat := ((3007227814905353327849 : Rat) / 183576138225000000000)
def q11EdgeS002G003082E0AtanReduced : Rat := ((183576138225000000000 : Rat) / 3007227814905353327849)
def q11EdgeS002G003082E0AtanRatio : Rat := ((183576138225000000000 : Rat) / 3007227814905353327849)
def q11EdgeS002G003082E0AtanDown : Rat := ((67119656701 : Rat) / 1099511627776)
def q11EdgeS002G003082E0AtanUp : Rat := ((33559828351 : Rat) / 549755813888)
def q11EdgeS002G003082E0AtanIndex : Nat := 0
theorem q11EdgeS002G003082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G003082E0AtanArgument = q11EdgeS002G003082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS002G003082E0AtanArgument = N3.frac (3007227814905353327849) (183576138225000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (183576138225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183576138224999999999 rfl
  have hInt5 : (0 : Int) * 183576138225000000000 ≤ (3007227814905353327849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007227814905353327849 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G003082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G003082E0AtanMagnitude = N3.frac (3007227814905353327849) (183576138225000000000) := rfl
  have hInt8 : (183576138225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (183576138225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3007227814905353327849 : Int) * 183576138225000000000 = (3007227814905353327849 : Int) * 183576138225000000000 := rfl
  have hBridge11 : q11EdgeS002G003082E0AtanArgument = q11EdgeS002G003082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G003082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS002G003082E0AtanMagnitude = q11EdgeS002G003082E0AtanReduced := by
  have hBridge1 : q11EdgeS002G003082E0AtanMagnitude = N3.frac (3007227814905353327849) (183576138225000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (183576138225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183576138224999999999 rfl
  have hInt5 : (1 : Int) * 183576138225000000000 < (3007227814905353327849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2823651676680353327848 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G003082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (183576138225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3007227814905353327849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3007227814905353327849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 183576138225000000000 * (3007227814905353327849 : Int) = (183576138225000000000 : Int) * 1 * (3007227814905353327849 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G003082E0AtanMagnitude) = N3.frac (183576138225000000000) (3007227814905353327849) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G003082E0AtanReduced = N3.frac (183576138225000000000) (3007227814905353327849) := rfl
  have hInt14 : (3007227814905353327849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3007227814905353327849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (183576138225000000000 : Int) * 3007227814905353327849 = (183576138225000000000 : Int) * 3007227814905353327849 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G003082E0AtanMagnitude) = q11EdgeS002G003082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G003082E0AtanIndex_exact : atIdx q11EdgeS002G003082E0AtanReduced = q11EdgeS002G003082E0AtanIndex := by
  have hBridge1 : q11EdgeS002G003082E0AtanReduced = N3.frac (183576138225000000000) (3007227814905353327849) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3007227814905353327849 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3007227814905353327848 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (183576138225000000000 : Int) * 8 < (1 : Int) * 3007227814905353327849 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1538618709105353327848 rfl
  have hBridge13 : q11EdgeS002G003082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G003082E0AtanIndex]
theorem q11EdgeS002G003082E0AtanRatio_exact : (q11EdgeS002G003082E0AtanReduced - (q11EdgeS002G003082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS002G003082E0AtanReduced * ((q11EdgeS002G003082E0AtanIndex : Rat) / 4)) = q11EdgeS002G003082E0AtanRatio := by
  have hBridge1 : q11EdgeS002G003082E0AtanReduced = N3.frac (183576138225000000000) (3007227814905353327849) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G003082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G003082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G003082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G003082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3007227814905353327849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3007227814905353327849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((183576138225000000000 : Int) * 1 - (0 : Int) * 3007227814905353327849) * (3007227814905353327849 : Int) = (183576138225000000000 : Int) * 3007227814905353327849 * 1 := rfl
  have hBridge16 : (q11EdgeS002G003082E0AtanReduced - ((q11EdgeS002G003082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (183576138225000000000) (3007227814905353327849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3007227814905353327849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (183576138225000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3007227814905353327849 * 1 := rfl
  have hBridge22 : (q11EdgeS002G003082E0AtanReduced * ((q11EdgeS002G003082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G003082E0AtanReduced * ((q11EdgeS002G003082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3007227814905353327849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3007227814905353327849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (183576138225000000000 : Int) * 1 * (3007227814905353327849 : Int) = (183576138225000000000 : Int) * 3007227814905353327849 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G003082E0AtanReduced - ((q11EdgeS002G003082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G003082E0AtanReduced * ((q11EdgeS002G003082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (183576138225000000000) (3007227814905353327849) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G003082E0AtanRatio = N3.frac (183576138225000000000) (3007227814905353327849) := rfl
  have hInt35 : (3007227814905353327849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3007227814905353327849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (183576138225000000000 : Int) * 3007227814905353327849 = (183576138225000000000 : Int) * 3007227814905353327849 := rfl
  have hBridge38 : ((q11EdgeS002G003082E0AtanReduced - ((q11EdgeS002G003082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G003082E0AtanReduced * ((q11EdgeS002G003082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G003082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G003082E0AtanDown_exact : rdn q11EdgeS002G003082E0AtanRatio = q11EdgeS002G003082E0AtanDown := by
  have hBridge1 : q11EdgeS002G003082E0AtanRatio = N3.frac (183576138225000000000) (3007227814905353327849) := rfl
  have hInt2 : 0 < (3007227814905353327849 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (67119656701 : Int) * 3007227814905353327849 ≤ (183576138225000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2456039165267217233851 rfl
  have hInt4 : (183576138225000000000 : Int) * 1099511627776 < ((67119656701 : Int)+1) * 3007227814905353327849 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 551188649638136093997 rfl
  have hBridge5 : (rdn q11EdgeS002G003082E0AtanRatio) = N3.frac (67119656701) 1099511627776 := root129_rdn_cert (67119656701 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G003082E0AtanDown = N3.frac (67119656701) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (67119656701 : Int) * 1099511627776 = (67119656701 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G003082E0AtanRatio) = q11EdgeS002G003082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G003082E0AtanUp_exact : rup q11EdgeS002G003082E0AtanRatio = q11EdgeS002G003082E0AtanUp := by
  have hBridge1 : q11EdgeS002G003082E0AtanRatio = N3.frac (183576138225000000000) (3007227814905353327849) := rfl
  have hInt2 : 0 < (3007227814905353327849 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((67119656702 : Int)-1) * 3007227814905353327849 < (183576138225000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2456039165267217233850 rfl
  have hInt4 : (183576138225000000000 : Int) * 1099511627776 ≤ (67119656702 : Int) * 3007227814905353327849 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 551188649638136093998 rfl
  have hBridge5 : (rup q11EdgeS002G003082E0AtanRatio) = N3.frac (67119656702) 1099511627776 := root129_rup_cert (67119656702 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G003082E0AtanUp = N3.frac (33559828351) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (67119656702 : Int) * 549755813888 = (33559828351 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G003082E0AtanRatio) = q11EdgeS002G003082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G003082E0AtanH0 : Rat := ((8936406364743505747344730578572389523055859382234441723561970499316843587626604638258268279245319276391173304992857938519053 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G003082E0AtanH1 : Rat := ((2461563572822115664103908400652628292700501547768784842436604926177904627680279332728289372342472987 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G003082E0AtanH2 : Rat := ((1221175286269796716827979319161559199702328563817077553933076665997057956093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G003082E0AtanH3 : Rat := ((144270577979249162037844968757720927740303672010735 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G003082E0AtanH4 : Rat := ((13257638580919980073937327 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G003082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G003082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G003082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G003082E0AtanP1 : Rat := ((4505048315660094203401 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G003082E0AtanP2 : Rat := ((20295460326431851782981608995993600759966801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G003082E0AtanP3 : Rat := ((91432029359138079554083675910790359573314807595134228717301290201 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G003082E0AtanP4 : Rat := ((411905709861769287732617710694130029060837008463866251458210501996156594496738622173601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G003082E0AtanP5 : Rat := ((1855655124423539184046107615912057417036530837769407579785433202882004818469795910426580483828508467226617001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G003082E0AtanP6 : Rat := ((8359815992730287738566731634399306389583864356908310445334562172294785831829327932706820883155588013811696102873340580019218620401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G003082E0AtanH6_exact : hsum (-q11EdgeS002G003082E0AtanDown ^ 2) 6 0 = q11EdgeS002G003082E0AtanH6 := by
  have hBridge1 : q11EdgeS002G003082E0AtanDown = N3.frac (67119656701) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67119656701 : Int) * (67119656701 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4505048315660094203401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G003082E0AtanDown * q11EdgeS002G003082E0AtanDown) = N3.frac (4505048315660094203401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082E0AtanDown ^ 2) = (q11EdgeS002G003082E0AtanDown * q11EdgeS002G003082E0AtanDown) := pow_two q11EdgeS002G003082E0AtanDown
  have hBridge8 : (q11EdgeS002G003082E0AtanDown ^ 2) = N3.frac (4505048315660094203401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082E0AtanDown ^ 2)) = N3.frac (-4505048315660094203401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4505048315660094203401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G003082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G003082E0AtanH5_exact : hsum (-q11EdgeS002G003082E0AtanDown ^ 2) 5 1 = q11EdgeS002G003082E0AtanH5 := by
  have hBridge1 : q11EdgeS002G003082E0AtanDown = N3.frac (67119656701) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67119656701 : Int) * (67119656701 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4505048315660094203401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G003082E0AtanDown * q11EdgeS002G003082E0AtanDown) = N3.frac (4505048315660094203401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082E0AtanDown ^ 2) = (q11EdgeS002G003082E0AtanDown * q11EdgeS002G003082E0AtanDown) := pow_two q11EdgeS002G003082E0AtanDown
  have hBridge8 : (q11EdgeS002G003082E0AtanDown ^ 2) = N3.frac (4505048315660094203401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082E0AtanDown ^ 2)) = N3.frac (-4505048315660094203401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4505048315660094203401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4505048315660094203401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G003082E0AtanDown ^ 2)) * q11EdgeS002G003082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G003082E0AtanDown ^ 2)) * q11EdgeS002G003082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G003082E0AtanDown ^ 2)) * q11EdgeS002G003082E0AtanH6)) = q11EdgeS002G003082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082E0AtanDown ^ 2) 5 0 q11EdgeS002G003082E0AtanH6 q11EdgeS002G003082E0AtanH5 q11EdgeS002G003082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8de284b6c40441d5 : q11EdgeS002G003082E0AtanH4 = N3.frac (13257638580919980073937327) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G003082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082E0AtanH4_exact : hsum (-q11EdgeS002G003082E0AtanDown ^ 2) 4 2 = q11EdgeS002G003082E0AtanH4 := by
  have hBridge1 : q11EdgeS002G003082E0AtanDown = N3.frac (67119656701) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67119656701 : Int) * (67119656701 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4505048315660094203401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G003082E0AtanDown * q11EdgeS002G003082E0AtanDown) = N3.frac (4505048315660094203401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082E0AtanDown ^ 2) = (q11EdgeS002G003082E0AtanDown * q11EdgeS002G003082E0AtanDown) := pow_two q11EdgeS002G003082E0AtanDown
  have hBridge8 : (q11EdgeS002G003082E0AtanDown ^ 2) = N3.frac (4505048315660094203401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082E0AtanDown ^ 2)) = N3.frac (-4505048315660094203401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4505048315660094203401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082E0AtanH4 = N3.frac (13257638580919980073937327) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8de284b6c40441d5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4505048315660094203401 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4505048315660094203401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G003082E0AtanDown ^ 2)) * q11EdgeS002G003082E0AtanH5) = N3.frac (-4505048315660094203401) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4505048315660094203401 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13257638580919980073937327 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G003082E0AtanDown ^ 2)) * q11EdgeS002G003082E0AtanH5)) = N3.frac (13257638580919980073937327) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13257638580919980073937327 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13257638580919980073937327 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G003082E0AtanDown ^ 2)) * q11EdgeS002G003082E0AtanH5)) = q11EdgeS002G003082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082E0AtanDown ^ 2) 4 1 q11EdgeS002G003082E0AtanH5 q11EdgeS002G003082E0AtanH4 q11EdgeS002G003082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_01795b80ae76d223 : q11EdgeS002G003082E0AtanH3 = N3.frac (144270577979249162037844968757720927740303672010735) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G003082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082E0AtanH3_exact : hsum (-q11EdgeS002G003082E0AtanDown ^ 2) 3 3 = q11EdgeS002G003082E0AtanH3 := by
  have hBridge1 : q11EdgeS002G003082E0AtanDown = N3.frac (67119656701) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67119656701 : Int) * (67119656701 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4505048315660094203401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G003082E0AtanDown * q11EdgeS002G003082E0AtanDown) = N3.frac (4505048315660094203401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082E0AtanDown ^ 2) = (q11EdgeS002G003082E0AtanDown * q11EdgeS002G003082E0AtanDown) := pow_two q11EdgeS002G003082E0AtanDown
  have hBridge8 : (q11EdgeS002G003082E0AtanDown ^ 2) = N3.frac (4505048315660094203401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082E0AtanDown ^ 2)) = N3.frac (-4505048315660094203401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4505048315660094203401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082E0AtanH3 = N3.frac (144270577979249162037844968757720927740303672010735) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_01795b80ae76d223
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082E0AtanH4 = N3.frac (13257638580919980073937327) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8de284b6c40441d5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4505048315660094203401 : Int) * (13257638580919980073937327 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-59726302358603837759975668741584457947664249127 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082E0AtanDown ^ 2)) * q11EdgeS002G003082E0AtanH4) = N3.frac (-59726302358603837759975668741584457947664249127) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-59726302358603837759975668741584457947664249127 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144270577979249162037844968757720927740303672010735 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G003082E0AtanDown ^ 2)) * q11EdgeS002G003082E0AtanH4)) = N3.frac (144270577979249162037844968757720927740303672010735) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144270577979249162037844968757720927740303672010735 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144270577979249162037844968757720927740303672010735 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G003082E0AtanDown ^ 2)) * q11EdgeS002G003082E0AtanH4)) = q11EdgeS002G003082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082E0AtanDown ^ 2) 3 2 q11EdgeS002G003082E0AtanH4 q11EdgeS002G003082E0AtanH3 q11EdgeS002G003082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0615a44d028f244e : q11EdgeS002G003082E0AtanH2 = N3.frac (1221175286269796716827979319161559199702328563817077553933076665997057956093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G003082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082E0AtanH2_exact : hsum (-q11EdgeS002G003082E0AtanDown ^ 2) 2 4 = q11EdgeS002G003082E0AtanH2 := by
  have hBridge1 : q11EdgeS002G003082E0AtanDown = N3.frac (67119656701) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67119656701 : Int) * (67119656701 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4505048315660094203401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G003082E0AtanDown * q11EdgeS002G003082E0AtanDown) = N3.frac (4505048315660094203401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082E0AtanDown ^ 2) = (q11EdgeS002G003082E0AtanDown * q11EdgeS002G003082E0AtanDown) := pow_two q11EdgeS002G003082E0AtanDown
  have hBridge8 : (q11EdgeS002G003082E0AtanDown ^ 2) = N3.frac (4505048315660094203401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082E0AtanDown ^ 2)) = N3.frac (-4505048315660094203401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4505048315660094203401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082E0AtanH2 = N3.frac (1221175286269796716827979319161559199702328563817077553933076665997057956093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0615a44d028f244e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082E0AtanH3 = N3.frac (144270577979249162037844968757720927740303672010735) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_01795b80ae76d223
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4505048315660094203401 : Int) * (144270577979249162037844968757720927740303672010735 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-649945924324724714649169770656666353223555343545276809039286299745509735 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082E0AtanDown ^ 2)) * q11EdgeS002G003082E0AtanH3) = N3.frac (-649945924324724714649169770656666353223555343545276809039286299745509735) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-649945924324724714649169770656666353223555343545276809039286299745509735 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221175286269796716827979319161559199702328563817077553933076665997057956093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G003082E0AtanDown ^ 2)) * q11EdgeS002G003082E0AtanH3)) = N3.frac (1221175286269796716827979319161559199702328563817077553933076665997057956093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221175286269796716827979319161559199702328563817077553933076665997057956093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221175286269796716827979319161559199702328563817077553933076665997057956093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G003082E0AtanDown ^ 2)) * q11EdgeS002G003082E0AtanH3)) = q11EdgeS002G003082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082E0AtanDown ^ 2) 2 3 q11EdgeS002G003082E0AtanH3 q11EdgeS002G003082E0AtanH2 q11EdgeS002G003082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2832c495f9c1deaa : q11EdgeS002G003082E0AtanH1 = N3.frac (2461563572822115664103908400652628292700501547768784842436604926177904627680279332728289372342472987) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G003082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082E0AtanH1_exact : hsum (-q11EdgeS002G003082E0AtanDown ^ 2) 1 5 = q11EdgeS002G003082E0AtanH1 := by
  have hBridge1 : q11EdgeS002G003082E0AtanDown = N3.frac (67119656701) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67119656701 : Int) * (67119656701 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4505048315660094203401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G003082E0AtanDown * q11EdgeS002G003082E0AtanDown) = N3.frac (4505048315660094203401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082E0AtanDown ^ 2) = (q11EdgeS002G003082E0AtanDown * q11EdgeS002G003082E0AtanDown) := pow_two q11EdgeS002G003082E0AtanDown
  have hBridge8 : (q11EdgeS002G003082E0AtanDown ^ 2) = N3.frac (4505048315660094203401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082E0AtanDown ^ 2)) = N3.frac (-4505048315660094203401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4505048315660094203401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082E0AtanH1 = N3.frac (2461563572822115664103908400652628292700501547768784842436604926177904627680279332728289372342472987) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2832c495f9c1deaa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082E0AtanH2 = N3.frac (1221175286269796716827979319161559199702328563817077553933076665997057956093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0615a44d028f244e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4505048315660094203401 : Int) * (1221175286269796716827979319161559199702328563817077553933076665997057956093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-5501453666535481062341669973204399665622175553149106852228130856759155596360502548231838069272293 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082E0AtanDown ^ 2)) * q11EdgeS002G003082E0AtanH2) = N3.frac (-5501453666535481062341669973204399665622175553149106852228130856759155596360502548231838069272293) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-5501453666535481062341669973204399665622175553149106852228130856759155596360502548231838069272293 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2461563572822115664103908400652628292700501547768784842436604926177904627680279332728289372342472987 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G003082E0AtanDown ^ 2)) * q11EdgeS002G003082E0AtanH2)) = N3.frac (2461563572822115664103908400652628292700501547768784842436604926177904627680279332728289372342472987) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2461563572822115664103908400652628292700501547768784842436604926177904627680279332728289372342472987 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2461563572822115664103908400652628292700501547768784842436604926177904627680279332728289372342472987 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G003082E0AtanDown ^ 2)) * q11EdgeS002G003082E0AtanH2)) = q11EdgeS002G003082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082E0AtanDown ^ 2) 1 4 q11EdgeS002G003082E0AtanH2 q11EdgeS002G003082E0AtanH1 q11EdgeS002G003082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_26852e4e759a49c2 : q11EdgeS002G003082E0AtanH0 = N3.frac (8936406364743505747344730578572389523055859382234441723561970499316843587626604638258268279245319276391173304992857938519053) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G003082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082E0AtanH0_exact : hsum (-q11EdgeS002G003082E0AtanDown ^ 2) 0 6 = q11EdgeS002G003082E0AtanH0 := by
  have hBridge1 : q11EdgeS002G003082E0AtanDown = N3.frac (67119656701) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67119656701 : Int) * (67119656701 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4505048315660094203401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G003082E0AtanDown * q11EdgeS002G003082E0AtanDown) = N3.frac (4505048315660094203401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082E0AtanDown ^ 2) = (q11EdgeS002G003082E0AtanDown * q11EdgeS002G003082E0AtanDown) := pow_two q11EdgeS002G003082E0AtanDown
  have hBridge8 : (q11EdgeS002G003082E0AtanDown ^ 2) = N3.frac (4505048315660094203401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082E0AtanDown ^ 2)) = N3.frac (-4505048315660094203401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4505048315660094203401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082E0AtanH0 = N3.frac (8936406364743505747344730578572389523055859382234441723561970499316843587626604638258268279245319276391173304992857938519053) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_26852e4e759a49c2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082E0AtanH1 = N3.frac (2461563572822115664103908400652628292700501547768784842436604926177904627680279332728289372342472987) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2832c495f9c1deaa
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4505048315660094203401 : Int) * (2461563572822115664103908400652628292700501547768784842436604926177904627680279332728289372342472987 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-11089462827632515813029352418046621496571189918817748396264171096500422661750101133452869870358309534231185892712126028787 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082E0AtanDown ^ 2)) * q11EdgeS002G003082E0AtanH1) = N3.frac (-11089462827632515813029352418046621496571189918817748396264171096500422661750101133452869870358309534231185892712126028787) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-11089462827632515813029352418046621496571189918817748396264171096500422661750101133452869870358309534231185892712126028787 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8936406364743505747344730578572389523055859382234441723561970499316843587626604638258268279245319276391173304992857938519053 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G003082E0AtanDown ^ 2)) * q11EdgeS002G003082E0AtanH1)) = N3.frac (8936406364743505747344730578572389523055859382234441723561970499316843587626604638258268279245319276391173304992857938519053) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8936406364743505747344730578572389523055859382234441723561970499316843587626604638258268279245319276391173304992857938519053 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8936406364743505747344730578572389523055859382234441723561970499316843587626604638258268279245319276391173304992857938519053 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G003082E0AtanDown ^ 2)) * q11EdgeS002G003082E0AtanH1)) = q11EdgeS002G003082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082E0AtanDown ^ 2) 0 5 q11EdgeS002G003082E0AtanH1 q11EdgeS002G003082E0AtanH0 q11EdgeS002G003082E0AtanH1_exact hBridge33
theorem q11EdgeS002G003082E0AtanP0_exact : (q11EdgeS002G003082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G003082E0AtanP0 := by
  have hBridge1 : q11EdgeS002G003082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G003082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_62cd297eda2f1c7e : q11EdgeS002G003082E0AtanP1 = N3.frac (4505048315660094203401) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G003082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082E0AtanP1_exact : (q11EdgeS002G003082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G003082E0AtanP1 := by
  have hBridge1 : q11EdgeS002G003082E0AtanP1 = N3.frac (4505048315660094203401) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_62cd297eda2f1c7e
  have hBridge2 : q11EdgeS002G003082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G003082E0AtanDown = N3.frac (67119656701) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67119656701 : Int) * (67119656701 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4505048315660094203401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G003082E0AtanDown * q11EdgeS002G003082E0AtanDown) = N3.frac (4505048315660094203401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082E0AtanDown ^ 2) = (q11EdgeS002G003082E0AtanDown * q11EdgeS002G003082E0AtanDown) := pow_two q11EdgeS002G003082E0AtanDown
  have hBridge10 : (q11EdgeS002G003082E0AtanDown ^ 2) = N3.frac (4505048315660094203401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4505048315660094203401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4505048315660094203401 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082E0AtanP0 * (q11EdgeS002G003082E0AtanDown ^ 2)) = N3.frac (4505048315660094203401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4505048315660094203401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4505048315660094203401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082E0AtanP0 * (q11EdgeS002G003082E0AtanDown ^ 2)) = q11EdgeS002G003082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082E0AtanDown ^ 2) 0 q11EdgeS002G003082E0AtanP0 q11EdgeS002G003082E0AtanP1 q11EdgeS002G003082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f4993494532feabd : q11EdgeS002G003082E0AtanP2 = N3.frac (20295460326431851782981608995993600759966801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G003082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082E0AtanP2_exact : (q11EdgeS002G003082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G003082E0AtanP2 := by
  have hBridge1 : q11EdgeS002G003082E0AtanP2 = N3.frac (20295460326431851782981608995993600759966801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f4993494532feabd
  have hBridge2 : q11EdgeS002G003082E0AtanP1 = N3.frac (4505048315660094203401) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_62cd297eda2f1c7e
  have hBridge3 : q11EdgeS002G003082E0AtanDown = N3.frac (67119656701) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67119656701 : Int) * (67119656701 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4505048315660094203401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G003082E0AtanDown * q11EdgeS002G003082E0AtanDown) = N3.frac (4505048315660094203401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082E0AtanDown ^ 2) = (q11EdgeS002G003082E0AtanDown * q11EdgeS002G003082E0AtanDown) := pow_two q11EdgeS002G003082E0AtanDown
  have hBridge10 : (q11EdgeS002G003082E0AtanDown ^ 2) = N3.frac (4505048315660094203401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4505048315660094203401 : Int) * (4505048315660094203401 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (20295460326431851782981608995993600759966801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082E0AtanP1 * (q11EdgeS002G003082E0AtanDown ^ 2)) = N3.frac (20295460326431851782981608995993600759966801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20295460326431851782981608995993600759966801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (20295460326431851782981608995993600759966801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082E0AtanP1 * (q11EdgeS002G003082E0AtanDown ^ 2)) = q11EdgeS002G003082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082E0AtanDown ^ 2) 1 q11EdgeS002G003082E0AtanP1 q11EdgeS002G003082E0AtanP2 q11EdgeS002G003082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_67da659ce8544b22 : q11EdgeS002G003082E0AtanP3 = N3.frac (91432029359138079554083675910790359573314807595134228717301290201) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G003082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082E0AtanP3_exact : (q11EdgeS002G003082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G003082E0AtanP3 := by
  have hBridge1 : q11EdgeS002G003082E0AtanP3 = N3.frac (91432029359138079554083675910790359573314807595134228717301290201) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_67da659ce8544b22
  have hBridge2 : q11EdgeS002G003082E0AtanP2 = N3.frac (20295460326431851782981608995993600759966801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f4993494532feabd
  have hBridge3 : q11EdgeS002G003082E0AtanDown = N3.frac (67119656701) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67119656701 : Int) * (67119656701 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4505048315660094203401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G003082E0AtanDown * q11EdgeS002G003082E0AtanDown) = N3.frac (4505048315660094203401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082E0AtanDown ^ 2) = (q11EdgeS002G003082E0AtanDown * q11EdgeS002G003082E0AtanDown) := pow_two q11EdgeS002G003082E0AtanDown
  have hBridge10 : (q11EdgeS002G003082E0AtanDown ^ 2) = N3.frac (4505048315660094203401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20295460326431851782981608995993600759966801 : Int) * (4505048315660094203401 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (91432029359138079554083675910790359573314807595134228717301290201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082E0AtanP2 * (q11EdgeS002G003082E0AtanDown ^ 2)) = N3.frac (91432029359138079554083675910790359573314807595134228717301290201) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (91432029359138079554083675910790359573314807595134228717301290201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (91432029359138079554083675910790359573314807595134228717301290201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082E0AtanP2 * (q11EdgeS002G003082E0AtanDown ^ 2)) = q11EdgeS002G003082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082E0AtanDown ^ 2) 2 q11EdgeS002G003082E0AtanP2 q11EdgeS002G003082E0AtanP3 q11EdgeS002G003082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1b48b09786217385 : q11EdgeS002G003082E0AtanP4 = N3.frac (411905709861769287732617710694130029060837008463866251458210501996156594496738622173601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G003082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082E0AtanP4_exact : (q11EdgeS002G003082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G003082E0AtanP4 := by
  have hBridge1 : q11EdgeS002G003082E0AtanP4 = N3.frac (411905709861769287732617710694130029060837008463866251458210501996156594496738622173601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1b48b09786217385
  have hBridge2 : q11EdgeS002G003082E0AtanP3 = N3.frac (91432029359138079554083675910790359573314807595134228717301290201) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_67da659ce8544b22
  have hBridge3 : q11EdgeS002G003082E0AtanDown = N3.frac (67119656701) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67119656701 : Int) * (67119656701 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4505048315660094203401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G003082E0AtanDown * q11EdgeS002G003082E0AtanDown) = N3.frac (4505048315660094203401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082E0AtanDown ^ 2) = (q11EdgeS002G003082E0AtanDown * q11EdgeS002G003082E0AtanDown) := pow_two q11EdgeS002G003082E0AtanDown
  have hBridge10 : (q11EdgeS002G003082E0AtanDown ^ 2) = N3.frac (4505048315660094203401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (91432029359138079554083675910790359573314807595134228717301290201 : Int) * (4505048315660094203401 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (411905709861769287732617710694130029060837008463866251458210501996156594496738622173601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082E0AtanP3 * (q11EdgeS002G003082E0AtanDown ^ 2)) = N3.frac (411905709861769287732617710694130029060837008463866251458210501996156594496738622173601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (411905709861769287732617710694130029060837008463866251458210501996156594496738622173601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (411905709861769287732617710694130029060837008463866251458210501996156594496738622173601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082E0AtanP3 * (q11EdgeS002G003082E0AtanDown ^ 2)) = q11EdgeS002G003082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082E0AtanDown ^ 2) 3 q11EdgeS002G003082E0AtanP3 q11EdgeS002G003082E0AtanP4 q11EdgeS002G003082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_972b795dad357c0b : q11EdgeS002G003082E0AtanP5 = N3.frac (1855655124423539184046107615912057417036530837769407579785433202882004818469795910426580483828508467226617001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G003082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082E0AtanP5_exact : (q11EdgeS002G003082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G003082E0AtanP5 := by
  have hBridge1 : q11EdgeS002G003082E0AtanP5 = N3.frac (1855655124423539184046107615912057417036530837769407579785433202882004818469795910426580483828508467226617001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_972b795dad357c0b
  have hBridge2 : q11EdgeS002G003082E0AtanP4 = N3.frac (411905709861769287732617710694130029060837008463866251458210501996156594496738622173601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1b48b09786217385
  have hBridge3 : q11EdgeS002G003082E0AtanDown = N3.frac (67119656701) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67119656701 : Int) * (67119656701 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4505048315660094203401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G003082E0AtanDown * q11EdgeS002G003082E0AtanDown) = N3.frac (4505048315660094203401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082E0AtanDown ^ 2) = (q11EdgeS002G003082E0AtanDown * q11EdgeS002G003082E0AtanDown) := pow_two q11EdgeS002G003082E0AtanDown
  have hBridge10 : (q11EdgeS002G003082E0AtanDown ^ 2) = N3.frac (4505048315660094203401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (411905709861769287732617710694130029060837008463866251458210501996156594496738622173601 : Int) * (4505048315660094203401 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1855655124423539184046107615912057417036530837769407579785433202882004818469795910426580483828508467226617001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082E0AtanP4 * (q11EdgeS002G003082E0AtanDown ^ 2)) = N3.frac (1855655124423539184046107615912057417036530837769407579785433202882004818469795910426580483828508467226617001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1855655124423539184046107615912057417036530837769407579785433202882004818469795910426580483828508467226617001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1855655124423539184046107615912057417036530837769407579785433202882004818469795910426580483828508467226617001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082E0AtanP4 * (q11EdgeS002G003082E0AtanDown ^ 2)) = q11EdgeS002G003082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082E0AtanDown ^ 2) 4 q11EdgeS002G003082E0AtanP4 q11EdgeS002G003082E0AtanP5 q11EdgeS002G003082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3bf8880d00126615 : q11EdgeS002G003082E0AtanP6 = N3.frac (8359815992730287738566731634399306389583864356908310445334562172294785831829327932706820883155588013811696102873340580019218620401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G003082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082E0AtanP6_exact : (q11EdgeS002G003082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G003082E0AtanP6 := by
  have hBridge1 : q11EdgeS002G003082E0AtanP6 = N3.frac (8359815992730287738566731634399306389583864356908310445334562172294785831829327932706820883155588013811696102873340580019218620401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3bf8880d00126615
  have hBridge2 : q11EdgeS002G003082E0AtanP5 = N3.frac (1855655124423539184046107615912057417036530837769407579785433202882004818469795910426580483828508467226617001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_972b795dad357c0b
  have hBridge3 : q11EdgeS002G003082E0AtanDown = N3.frac (67119656701) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67119656701 : Int) * (67119656701 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4505048315660094203401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G003082E0AtanDown * q11EdgeS002G003082E0AtanDown) = N3.frac (4505048315660094203401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082E0AtanDown ^ 2) = (q11EdgeS002G003082E0AtanDown * q11EdgeS002G003082E0AtanDown) := pow_two q11EdgeS002G003082E0AtanDown
  have hBridge10 : (q11EdgeS002G003082E0AtanDown ^ 2) = N3.frac (4505048315660094203401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1855655124423539184046107615912057417036530837769407579785433202882004818469795910426580483828508467226617001 : Int) * (4505048315660094203401 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (8359815992730287738566731634399306389583864356908310445334562172294785831829327932706820883155588013811696102873340580019218620401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082E0AtanP5 * (q11EdgeS002G003082E0AtanDown ^ 2)) = N3.frac (8359815992730287738566731634399306389583864356908310445334562172294785831829327932706820883155588013811696102873340580019218620401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8359815992730287738566731634399306389583864356908310445334562172294785831829327932706820883155588013811696102873340580019218620401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (8359815992730287738566731634399306389583864356908310445334562172294785831829327932706820883155588013811696102873340580019218620401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082E0AtanP5 * (q11EdgeS002G003082E0AtanDown ^ 2)) = q11EdgeS002G003082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082E0AtanDown ^ 2) 5 q11EdgeS002G003082E0AtanP5 q11EdgeS002G003082E0AtanP6 q11EdgeS002G003082E0AtanP5_exact hBridge19
def q11EdgeS002G003082E0AtanSeries : QI := ⟨((9426612201877408615686147267919652061837590731923540628537548495172296408274005855457105350209836903656499219641221158936143560373143456082357388439122679941099 : Rat) / (45045 * 2 ^ 520)), ((9426612202018031667613429180996159263065872915879130676070125661189775469302834580780431837161399083213696409891973886890725283650990862626095249473692373628949 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G003082E0AtanShifted : QI := ⟨((9426612201877408615686147267919652061837590731923540628537548495172296408274005855457105350209836903656499219641221158936143560373143456082357388439122679941099 : Rat) / (45045 * 2 ^ 520)), ((9426612202018031667613429180996159263065872915879130676070125661189775469302834580780431837161399083213696409891973886890725283650990862626095249473692373628949 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G003082E0AtanPositive : QI := ⟨((4452476236736372158447645689741701531613664560454095984412522635432069522502154209519897157001346048574662017537751658942266079228363982279012626621032506238423145903216311807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4452476236739054330320744901235727057426894721886212367797462428995051453071693522676422930406267212548028734643326090915284010291909601188265618505420243211979540342168437249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G003082E0AtanValue : QI := ⟨((830036178551 : Rat) / 549755813888), ((103754522319 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_e38ea6f484f1bc88 : q11EdgeS002G003082E0AtanSeries.lo = N3.frac (9426612201877408615686147267919652061837590731923540628537548495172296408274005855457105350209836903656499219641221158936143560373143456082357388439122679941099) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G003082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c466f70740dd7bca : q11EdgeS002G003082E0AtanSeries.hi = N3.frac (9426612202018031667613429180996159263065872915879130676070125661189775469302834580780431837161399083213696409891973886890725283650990862626095249473692373628949) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G003082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082E0AtanSeries_exact : atser q11EdgeS002G003082E0AtanRatio = q11EdgeS002G003082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G003082E0AtanRatio q11EdgeS002G003082E0AtanDown q11EdgeS002G003082E0AtanUp q11EdgeS002G003082E0AtanH0 q11EdgeS002G003082E0AtanP6 q11EdgeS002G003082E0AtanSeries
    q11EdgeS002G003082E0AtanDown_exact q11EdgeS002G003082E0AtanUp_exact q11EdgeS002G003082E0AtanH0_exact q11EdgeS002G003082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082E0AtanDown = N3.frac (67119656701) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G003082E0AtanUp = N3.frac (33559828351) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G003082E0AtanH0 = N3.frac (8936406364743505747344730578572389523055859382234441723561970499316843587626604638258268279245319276391173304992857938519053) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_26852e4e759a49c2
  have hBridge7 : q11EdgeS002G003082E0AtanP6 = N3.frac (8359815992730287738566731634399306389583864356908310445334562172294785831829327932706820883155588013811696102873340580019218620401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3bf8880d00126615
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (67119656701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67119656701 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G003082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (67119656701 : Int) * (8936406364743505747344730578572389523055859382234441723561970499316843587626604638258268279245319276391173304992857938519053 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (599808527342215495680998758735115891464758406182105666783870202813236096628410914694149257477703833192513286417716194090261401707624153 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G003082E0AtanDown * q11EdgeS002G003082E0AtanH0) = N3.frac (599808527342215495680998758735115891464758406182105666783870202813236096628410914694149257477703833192513286417716194090261401707624153) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (67119656701 : Int) * (8359815992730287738566731634399306389583864356908310445334562172294785831829327932706820883155588013811696102873340580019218620401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (561107979515586424697548665080478087221384737884635934824788240094566838404703209666831847358500701056831488883398199415942173783581954957101 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G003082E0AtanDown * q11EdgeS002G003082E0AtanP6) = N3.frac (561107979515586424697548665080478087221384737884635934824788240094566838404703209666831847358500701056831488883398199415942173783581954957101) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (561107979515586424697548665080478087221384737884635934824788240094566838404703209666831847358500701056831488883398199415942173783581954957101 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (561107979515586424697548665080478087221384737884635934824788240094566838404703209666831847358500701056831488883398199415942173783581954957101 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G003082E0AtanDown * q11EdgeS002G003082E0AtanP6) / (13 : Rat)) = N3.frac (561107979515586424697548665080478087221384737884635934824788240094566838404703209666831847358500701056831488883398199415942173783581954957101) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((599808527342215495680998758735115891464758406182105666783870202813236096628410914694149257477703833192513286417716194090261401707624153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (561107979515586424697548665080478087221384737884635934824788240094566838404703209666831847358500701056831488883398199415942173783581954957101 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9426612201877408615686147267919652061837590731923540628537548495172296408274005855457105350209836903656499219641221158936143560373143456082357388439122679941099 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G003082E0AtanDown * q11EdgeS002G003082E0AtanH0) - ((q11EdgeS002G003082E0AtanDown * q11EdgeS002G003082E0AtanP6) / (13 : Rat))) = N3.frac (9426612201877408615686147267919652061837590731923540628537548495172296408274005855457105350209836903656499219641221158936143560373143456082357388439122679941099) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((599808527342215495680998758735115891464758406182105666783870202813236096628410914694149257477703833192513286417716194090261401707624153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (561107979515586424697548665080478087221384737884635934824788240094566838404703209666831847358500701056831488883398199415942173783581954957101 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9426612201877412504164445310933575215849839739636685072733782035699324744056509710805295494803079894801201414051079482778361522322665408561621708662070532651029 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G003082E0AtanDown * q11EdgeS002G003082E0AtanH0) + ((q11EdgeS002G003082E0AtanDown * q11EdgeS002G003082E0AtanP6) / (13 : Rat))) = N3.frac (9426612201877412504164445310933575215849839739636685072733782035699324744056509710805295494803079894801201414051079482778361522322665408561621708662070532651029) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((33559828351 : Int) * 1099511627776 - (67119656701 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G003082E0AtanUp - q11EdgeS002G003082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((9426612201877412504164445310933575215849839739636685072733782035699324744056509710805295494803079894801201414051079482778361522322665408561621708662070532651029 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9426612202018031667613429180996159263065872915879130676070125661189775469302834580780431837161399083213696409891973886890725283650990862626095249473692373628949 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G003082E0AtanDown * q11EdgeS002G003082E0AtanH0) + ((q11EdgeS002G003082E0AtanDown * q11EdgeS002G003082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G003082E0AtanUp - q11EdgeS002G003082E0AtanDown)) = N3.frac (9426612202018031667613429180996159263065872915879130676070125661189775469302834580780431837161399083213696409891973886890725283650990862626095249473692373628949) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G003082E0AtanSeries.lo = N3.frac (9426612201877408615686147267919652061837590731923540628537548495172296408274005855457105350209836903656499219641221158936143560373143456082357388439122679941099) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e38ea6f484f1bc88
  have hBridge52 : q11EdgeS002G003082E0AtanSeries.hi = N3.frac (9426612202018031667613429180996159263065872915879130676070125661189775469302834580780431837161399083213696409891973886890725283650990862626095249473692373628949) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c466f70740dd7bca
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (9426612201877408615686147267919652061837590731923540628537548495172296408274005855457105350209836903656499219641221158936143560373143456082357388439122679941099 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9426612201877408615686147267919652061837590731923540628537548495172296408274005855457105350209836903656499219641221158936143560373143456082357388439122679941099 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G003082E0AtanDown * q11EdgeS002G003082E0AtanH0) - ((q11EdgeS002G003082E0AtanDown * q11EdgeS002G003082E0AtanP6) / (13 : Rat))) = q11EdgeS002G003082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (9426612202018031667613429180996159263065872915879130676070125661189775469302834580780431837161399083213696409891973886890725283650990862626095249473692373628949 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9426612202018031667613429180996159263065872915879130676070125661189775469302834580780431837161399083213696409891973886890725283650990862626095249473692373628949 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G003082E0AtanDown * q11EdgeS002G003082E0AtanH0) + ((q11EdgeS002G003082E0AtanDown * q11EdgeS002G003082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G003082E0AtanUp - q11EdgeS002G003082E0AtanDown)) = q11EdgeS002G003082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7b101fbad6cc129f : q11EdgeS002G003082E0AtanShifted.lo = N3.frac (9426612201877408615686147267919652061837590731923540628537548495172296408274005855457105350209836903656499219641221158936143560373143456082357388439122679941099) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G003082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1e220127d7b7ad03 : q11EdgeS002G003082E0AtanShifted.hi = N3.frac (9426612202018031667613429180996159263065872915879130676070125661189775469302834580780431837161399083213696409891973886890725283650990862626095249473692373628949) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G003082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082E0AtanShifted_exact : atanS q11EdgeS002G003082E0AtanReduced = q11EdgeS002G003082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G003082E0AtanReduced q11EdgeS002G003082E0AtanRatio q11EdgeS002G003082E0AtanIndex q11EdgeS002G003082E0AtanSeries q11EdgeS002G003082E0AtanShifted
    q11EdgeS002G003082E0AtanIndex_exact q11EdgeS002G003082E0AtanRatio_exact q11EdgeS002G003082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082E0AtanSeries.lo = N3.frac (9426612201877408615686147267919652061837590731923540628537548495172296408274005855457105350209836903656499219641221158936143560373143456082357388439122679941099) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e38ea6f484f1bc88
  have hBridge5 : q11EdgeS002G003082E0AtanSeries.hi = N3.frac (9426612202018031667613429180996159263065872915879130676070125661189775469302834580780431837161399083213696409891973886890725283650990862626095249473692373628949) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c466f70740dd7bca
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (9426612201877408615686147267919652061837590731923540628537548495172296408274005855457105350209836903656499219641221158936143560373143456082357388439122679941099 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9426612201877408615686147267919652061837590731923540628537548495172296408274005855457105350209836903656499219641221158936143560373143456082357388439122679941099 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G003082E0AtanSeries.lo) = N3.frac (9426612201877408615686147267919652061837590731923540628537548495172296408274005855457105350209836903656499219641221158936143560373143456082357388439122679941099) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (9426612202018031667613429180996159263065872915879130676070125661189775469302834580780431837161399083213696409891973886890725283650990862626095249473692373628949 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9426612202018031667613429180996159263065872915879130676070125661189775469302834580780431837161399083213696409891973886890725283650990862626095249473692373628949 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G003082E0AtanSeries.hi) = N3.frac (9426612202018031667613429180996159263065872915879130676070125661189775469302834580780431837161399083213696409891973886890725283650990862626095249473692373628949) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G003082E0AtanShifted.lo = N3.frac (9426612201877408615686147267919652061837590731923540628537548495172296408274005855457105350209836903656499219641221158936143560373143456082357388439122679941099) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7b101fbad6cc129f
  have hBridge17 : q11EdgeS002G003082E0AtanShifted.hi = N3.frac (9426612202018031667613429180996159263065872915879130676070125661189775469302834580780431837161399083213696409891973886890725283650990862626095249473692373628949) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1e220127d7b7ad03
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (9426612201877408615686147267919652061837590731923540628537548495172296408274005855457105350209836903656499219641221158936143560373143456082357388439122679941099 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9426612201877408615686147267919652061837590731923540628537548495172296408274005855457105350209836903656499219641221158936143560373143456082357388439122679941099 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G003082E0AtanSeries.lo) = q11EdgeS002G003082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (9426612202018031667613429180996159263065872915879130676070125661189775469302834580780431837161399083213696409891973886890725283650990862626095249473692373628949 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9426612202018031667613429180996159263065872915879130676070125661189775469302834580780431837161399083213696409891973886890725283650990862626095249473692373628949 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G003082E0AtanSeries.hi) = q11EdgeS002G003082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G003082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3ce9b2b1229cd58b : q11EdgeS002G003082E0AtanPositive.lo = N3.frac (4452476236736372158447645689741701531613664560454095984412522635432069522502154209519897157001346048574662017537751658942266079228363982279012626621032506238423145903216311807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G003082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_27a6af08b0deca77 : q11EdgeS002G003082E0AtanPositive.hi = N3.frac (4452476236739054330320744901235727057426894721886212367797462428995051453071693522676422930406267212548028734643326090915284010291909601188265618505420243211979540342168437249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G003082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082E0AtanPositive_exact : atanP q11EdgeS002G003082E0AtanMagnitude = q11EdgeS002G003082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G003082E0AtanMagnitude q11EdgeS002G003082E0AtanReduced q11EdgeS002G003082E0AtanShifted q11EdgeS002G003082E0AtanPositive
    q11EdgeS002G003082E0AtanReduced_exact q11EdgeS002G003082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082E0AtanMagnitude = N3.frac (3007227814905353327849) (183576138225000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (183576138225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183576138224999999999 rfl
  have hInt7 : (1 : Int) * 183576138225000000000 < (3007227814905353327849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2823651676680353327848 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G003082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G003082E0AtanShifted.lo = N3.frac (9426612201877408615686147267919652061837590731923540628537548495172296408274005855457105350209836903656499219641221158936143560373143456082357388439122679941099) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7b101fbad6cc129f
  have hBridge24 : q11EdgeS002G003082E0AtanShifted.hi = N3.frac (9426612202018031667613429180996159263065872915879130676070125661189775469302834580780431837161399083213696409891973886890725283650990862626095249473692373628949) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1e220127d7b7ad03
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (9426612202018031667613429180996159263065872915879130676070125661189775469302834580780431837161399083213696409891973886890725283650990862626095249473692373628949 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4452476236736372158447645689741701531613664560454095984412522635432069522502154209519897157001346048574662017537751658942266079228363982279012626621032506238423145903216311807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G003082E0AtanShifted.hi) = N3.frac (4452476236736372158447645689741701531613664560454095984412522635432069522502154209519897157001346048574662017537751658942266079228363982279012626621032506238423145903216311807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (9426612201877408615686147267919652061837590731923540628537548495172296408274005855457105350209836903656499219641221158936143560373143456082357388439122679941099 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4452476236739054330320744901235727057426894721886212367797462428995051453071693522676422930406267212548028734643326090915284010291909601188265618505420243211979540342168437249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G003082E0AtanShifted.lo) = N3.frac (4452476236739054330320744901235727057426894721886212367797462428995051453071693522676422930406267212548028734643326090915284010291909601188265618505420243211979540342168437249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G003082E0AtanPositive.lo = N3.frac (4452476236736372158447645689741701531613664560454095984412522635432069522502154209519897157001346048574662017537751658942266079228363982279012626621032506238423145903216311807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ce9b2b1229cd58b
  have hBridge46 : q11EdgeS002G003082E0AtanPositive.hi = N3.frac (4452476236739054330320744901235727057426894721886212367797462428995051453071693522676422930406267212548028734643326090915284010291909601188265618505420243211979540342168437249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_27a6af08b0deca77
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4452476236736372158447645689741701531613664560454095984412522635432069522502154209519897157001346048574662017537751658942266079228363982279012626621032506238423145903216311807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4452476236736372158447645689741701531613664560454095984412522635432069522502154209519897157001346048574662017537751658942266079228363982279012626621032506238423145903216311807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G003082E0AtanShifted.hi) = q11EdgeS002G003082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4452476236739054330320744901235727057426894721886212367797462428995051453071693522676422930406267212548028734643326090915284010291909601188265618505420243211979540342168437249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4452476236739054330320744901235727057426894721886212367797462428995051453071693522676422930406267212548028734643326090915284010291909601188265618505420243211979540342168437249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G003082E0AtanShifted.lo) = q11EdgeS002G003082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G003082E0AtanValue_exact : atanI q11EdgeS002G003082E0AtanArgument = q11EdgeS002G003082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G003082E0AtanArgument q11EdgeS002G003082E0AtanMagnitude q11EdgeS002G003082E0AtanPositive q11EdgeS002G003082E0AtanValue
    q11EdgeS002G003082E0AtanMagnitude_exact q11EdgeS002G003082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082E0AtanArgument = N3.frac (3007227814905353327849) (183576138225000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (183576138225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183576138224999999999 rfl
  have hInt7 : (0 : Int) * 183576138225000000000 ≤ (3007227814905353327849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007227814905353327849 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G003082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G003082E0AtanPositive.lo = N3.frac (4452476236736372158447645689741701531613664560454095984412522635432069522502154209519897157001346048574662017537751658942266079228363982279012626621032506238423145903216311807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ce9b2b1229cd58b
  have hBridge10 : q11EdgeS002G003082E0AtanPositive.hi = N3.frac (4452476236739054330320744901235727057426894721886212367797462428995051453071693522676422930406267212548028734643326090915284010291909601188265618505420243211979540342168437249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_27a6af08b0deca77
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1660072357102 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4452476236736372158447645689741701531613664560454095984412522635432069522502154209519897157001346048574662017537751658942266079228363982279012626621032506238423145903216311807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2890955892938450024302701332671472191253614478541990060128576342960355461908471022846392341899090044174317066754222032222313623036016531257885739139977590720112748749737951232 rfl
  have hInt13 : (4452476236736372158447645689741701531613664560454095984412522635432069522502154209519897157001346048574662017537751658942266079228363982279012626621032506238423145903216311807 : Int) * 1099511627776 < ((1660072357102 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 58041705715184186392181265200511884978358340738207008716920850557451475272500283647945684277317011002916746976296835749890203386171619343857931365291247679887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G003082E0AtanPositive.lo) = N3.frac (1660072357102) 1099511627776 := root129_rdn_cert (1660072357102 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1660072357104 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4452476236739054330320744901235727057426894721886212367797462428995051453071693522676422930406267212548028734643326090915284010291909601188265618505420243211979540342168437249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2891037456451132749345913520598489067787181679515026215474748406431733495884165509694253285031730024728530195203227859164908137559951115657420349562639869625878453218101428223 rfl
  have hInt17 : (4452476236739054330320744901235727057426894721886212367797462428995051453071693522676422930406267212548028734643326090915284010291909601188265618505420243211979540342168437249 : Int) * 1099511627776 ≤ (1660072357104 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 57960142202501461348969077273495008444791139765170853370748787086073441296805796800084741144677030448703618527291008807295688862237034944323320942628968774121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G003082E0AtanPositive.hi) = N3.frac (1660072357104) 1099511627776 := root129_rup_cert (1660072357104 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G003082E0AtanValue.lo = N3.frac (830036178551) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G003082E0AtanValue.hi = N3.frac (103754522319) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1660072357102 : Int) * 549755813888 = (830036178551 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G003082E0AtanPositive.lo) = q11EdgeS002G003082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1660072357104 : Int) * 68719476736 = (103754522319 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G003082E0AtanPositive.hi) = q11EdgeS002G003082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G003082E0 : EV := ⟨⟨((-84831793577 : Rat) / 1099511627776), ((-10603974159 : Rat) / 137438953472)⟩, ⟨((1925531811659 : Rat) / 2199023255552), ((1925531811913 : Rat) / 2199023255552)⟩, ⟨((830036178551 : Rat) / 549755813888), ((103754522319 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS002G003082E0AtU_exact : edge q11EdgeS002G003082E0U q11EdgeS002G003082Y = q11EdgeS002G003082E0 := by
  refine q11Edge082_exact q11EdgeS002G003082E0U q11EdgeS002G003082Y q11EdgeS002G003082E0LogArgument q11EdgeS002G003082E0AtanArgument q11EdgeS002G003082E0LogValue q11EdgeS002G003082E0AtanValue q11EdgeS002G003082E0
    q11EdgeS002G003082E0LogArgument_exact q11EdgeS002G003082E0AtanArgument_exact q11EdgeS002G003082E0LogValue_exact q11EdgeS002G003082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082E0U = N3.frac (3007227814905353327849) (1255141045903107005000) := rfl
  have hBridge5 : q11EdgeS002G003082Y = N3.frac (36715227645000000) (251028209180621401) := rfl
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
  have hInt17 : 0 < (1255141045903107005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1255141045903107004999 rfl
  have hInt18 : (0 : Int) * 1255141045903107005000 ≤ (3007227814905353327849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007227814905353327849 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G003082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251028209180621401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251028209180621400 rfl
  have hInt22 : (0 : Int) * 251028209180621401 ≤ (36715227645000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36715227645000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G003082E0LogValue.lo = N3.frac (1925531811659) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G003082E0LogValue.hi = N3.frac (1925531811913) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1925531811659 : Int) * (2199023255552 : Int) = (1925531811659 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082E0LogValue.lo) = N3.frac (1925531811659) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1925531811913 : Int) * (2199023255552 : Int) = (1925531811913 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082E0LogValue.hi) = N3.frac (1925531811913) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G003082E0AtanValue.lo = N3.frac (830036178551) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G003082E0AtanValue.hi = N3.frac (103754522319) (68719476736) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1925531811659 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-273491443893 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082E0LogValue.lo) - (1 : Rat)) = N3.frac (-273491443893) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2760084348938792638086916341760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3007227814905353327849 : Int) * (-273491443893 : Int) * (2760084348938792638086916341760000 : Int) = (-822451077213656428768755617876157 : Int) * 1255141045903107005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G003082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082E0LogValue.lo) - (1 : Rat))) = N3.frac (-822451077213656428768755617876157) (2760084348938792638086916341760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2156315897608431748505403392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (36715227645000000 : Int) * (830036178551 : Int) * (2156315897608431748505403392 : Int) = (476171363266966113162421875 : Int) * 251028209180621401 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G003082Y * q11EdgeS002G003082E0AtanValue.lo) = N3.frac (476171363266966113162421875) (2156315897608431748505403392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2760084348938792638086916341760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2156315897608431748505403392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2760084348938792638086916341760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-822451077213656428768755617876157 : Int) * 2156315897608431748505403392 + (476171363266966113162421875 : Int) * 2760084348938792638086916341760000) * (2760084348938792638086916341760000 : Int) = (-212951732231939803920855617876157 : Int) * 2760084348938792638086916341760000 * 2156315897608431748505403392 := rfl
  have hBridge57 : ((q11EdgeS002G003082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082E0AtanValue.lo)) = N3.frac (-212951732231939803920855617876157) (2760084348938792638086916341760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1925531811913 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-273491443639 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082E0LogValue.hi) - (1 : Rat)) = N3.frac (-273491443639) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2760084348938792638086916341760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3007227814905353327849 : Int) * (-273491443639 : Int) * (2760084348938792638086916341760000 : Int) = (-822451076449820563782795872602511 : Int) * 1255141045903107005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G003082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082E0LogValue.hi) - (1 : Rat))) = N3.frac (-822451076449820563782795872602511) (2760084348938792638086916341760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (269539487201053968563175424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (36715227645000000 : Int) * (103754522319 : Int) * (269539487201053968563175424 : Int) = (59521420408442473574296875 : Int) * 251028209180621401 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS002G003082Y * q11EdgeS002G003082E0AtanValue.hi) = N3.frac (59521420408442473574296875) (269539487201053968563175424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2760084348938792638086916341760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (269539487201053968563175424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2760084348938792638086916341760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-822451076449820563782795872602511 : Int) * 269539487201053968563175424 + (59521420408442473574296875 : Int) * 2760084348938792638086916341760000) * (2760084348938792638086916341760000 : Int) = (-212951731467369634381995872602511 : Int) * 2760084348938792638086916341760000 * 269539487201053968563175424 := rfl
  have hBridge77 : ((q11EdgeS002G003082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082E0AtanValue.hi)) = N3.frac (-212951731467369634381995872602511) (2760084348938792638086916341760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2760084348938792638086916341760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-84831793577 : Int) * 2760084348938792638086916341760000 ≤ (-212951732231939803920855617876157 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 225076694730327802964677826183168 rfl
  have hInt80 : (-212951732231939803920855617876157 : Int) * 1099511627776 < ((-84831793577 : Int)+1) * 2760084348938792638086916341760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2535007654208464835122238515576831 rfl
  have hBridge81 : (rdn ((q11EdgeS002G003082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082E0AtanValue.lo))) = N3.frac (-84831793577) 1099511627776 := root129_rdn_cert (-84831793577 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2760084348938792638086916341760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-84831793272 : Int)-1) * 2760084348938792638086916341760000 < (-212951731467369634381995872602511 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1813226275981335637329345945534463 rfl
  have hInt84 : (-212951731467369634381995872602511 : Int) * 1099511627776 ≤ (-84831793272 : Int) * 2760084348938792638086916341760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 946858072957457000757570396225536 rfl
  have hBridge85 : (rup ((q11EdgeS002G003082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082E0AtanValue.hi))) = N3.frac (-84831793272) 1099511627776 := root129_rup_cert (-84831793272 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G003082E0.g.lo = N3.frac (-84831793577) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-84831793577 : Int) * 1099511627776 = (-84831793577 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G003082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082E0AtanValue.lo))) = q11EdgeS002G003082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G003082E0.g.hi = N3.frac (-10603974159) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-84831793272 : Int) * 137438953472 = (-10603974159 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G003082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082E0AtanValue.hi))) = q11EdgeS002G003082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G003082E0.l.lo = N3.frac (1925531811659) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1925531811659 : Int) * 2199023255552 = (1925531811659 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082E0LogValue.lo) = q11EdgeS002G003082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G003082E0.l.hi = N3.frac (1925531811913) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1925531811913 : Int) * 2199023255552 = (1925531811913 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082E0LogValue.hi) = q11EdgeS002G003082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G003082E0.a.lo = N3.frac (830036178551) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (830036178551 : Int) * 549755813888 = (830036178551 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G003082E0AtanValue.lo = q11EdgeS002G003082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G003082E0.a.hi = N3.frac (103754522319) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (103754522319 : Int) * 68719476736 = (103754522319 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS002G003082E0AtanValue.hi = q11EdgeS002G003082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G003082E0_exact : edge (q11EdgeS002G003082X) q11EdgeS002G003082Y = q11EdgeS002G003082E0 := by
  rw [q11EdgeS002G003082E0U_exact]
  exact q11EdgeS002G003082E0AtU_exact

end Li2Lean.P0.Q11Data
end
