/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G027.Coordinates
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
def q11EdgeS002G027082F04U : Rat := ((34680527714149890336989 : Rat) / 5034145872028573805000)
def q11EdgeS002G027082F04LogArgument : Rat := ((1203634324369443837222040594739414675981586121 : Rat) / 25342624660862329788976982382332178025000000)
def q11EdgeS002G027082F04AtanArgument : Rat := ((34680527714149890336989 : Rat) / 946214477550000000000)
theorem q11EdgeS002G027082F04U_exact : q11EdgeS002G027082X + frequencyEdge 4 = q11EdgeS002G027082F04U := by
  have hBridge1 : q11EdgeS002G027082X = N3.frac (12026871290021308214489) (5034145872028573805000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12026871290021308214489 : Int) * 2 + (9 : Int) * 5034145872028573805000) * (5034145872028573805000 : Int) = (34680527714149890336989 : Int) * 5034145872028573805000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G027082X + frequencyEdge 4) = N3.frac (34680527714149890336989) (5034145872028573805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G027082F04U = N3.frac (34680527714149890336989) (5034145872028573805000) := rfl
  have hInt9 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34680527714149890336989 : Int) * 5034145872028573805000 = (34680527714149890336989 : Int) * 5034145872028573805000 := rfl
  have hBridge12 : (q11EdgeS002G027082X + frequencyEdge 4) = q11EdgeS002G027082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G027082F04LogArgument_exact : q11EdgeS002G027082F04U ^ 2 + q11EdgeS002G027082Y ^ 2 = q11EdgeS002G027082F04LogArgument := by
  have hBridge1 : q11EdgeS002G027082F04U = N3.frac (34680527714149890336989) (5034145872028573805000) := rfl
  have hInt2 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34680527714149890336989 : Int) * (34680527714149890336989 : Int) * (25342624660862329788976982382332178025000000 : Int) = (1202739002531918617768038094739414675981586121 : Int) * 5034145872028573805000 * 5034145872028573805000 := rfl
  have hBridge6 : (q11EdgeS002G027082F04U * q11EdgeS002G027082F04U) = N3.frac (1202739002531918617768038094739414675981586121) (25342624660862329788976982382332178025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F04U ^ 2) = (q11EdgeS002G027082F04U * q11EdgeS002G027082F04U) := pow_two q11EdgeS002G027082F04U
  have hBridge8 : (q11EdgeS002G027082F04U ^ 2) = N3.frac (1202739002531918617768038094739414675981586121) (25342624660862329788976982382332178025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082Y = N3.frac (189242895510000000) (1006829174405714761) := rfl
  have hInt10 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1013704986434493191559079295293287121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (189242895510000000 : Int) * (189242895510000000 : Int) * (1013704986434493191559079295293287121 : Int) = (35812873501008778160100000000000000 : Int) * 1006829174405714761 * 1006829174405714761 := rfl
  have hBridge14 : (q11EdgeS002G027082Y * q11EdgeS002G027082Y) = N3.frac (35812873501008778160100000000000000) (1013704986434493191559079295293287121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G027082Y ^ 2) = (q11EdgeS002G027082Y * q11EdgeS002G027082Y) := pow_two q11EdgeS002G027082Y
  have hBridge16 : (q11EdgeS002G027082Y ^ 2) = N3.frac (35812873501008778160100000000000000) (1013704986434493191559079295293287121) := hBridge15.trans hBridge14
  have hInt17 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1013704986434493191559079295293287121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1202739002531918617768038094739414675981586121 : Int) * 1013704986434493191559079295293287121 + (35812873501008778160100000000000000 : Int) * 25342624660862329788976982382332178025000000) * (25342624660862329788976982382332178025000000 : Int) = (1203634324369443837222040594739414675981586121 : Int) * 25342624660862329788976982382332178025000000 * 1013704986434493191559079295293287121 := rfl
  have hBridge21 : ((q11EdgeS002G027082F04U ^ 2) + (q11EdgeS002G027082Y ^ 2)) = N3.frac (1203634324369443837222040594739414675981586121) (25342624660862329788976982382332178025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G027082F04LogArgument = N3.frac (1203634324369443837222040594739414675981586121) (25342624660862329788976982382332178025000000) := rfl
  have hInt23 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1203634324369443837222040594739414675981586121 : Int) * 25342624660862329788976982382332178025000000 = (1203634324369443837222040594739414675981586121 : Int) * 25342624660862329788976982382332178025000000 := rfl
  have hBridge26 : ((q11EdgeS002G027082F04U ^ 2) + (q11EdgeS002G027082Y ^ 2)) = q11EdgeS002G027082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G027082F04AtanArgument_exact : q11EdgeS002G027082F04U / q11EdgeS002G027082Y = q11EdgeS002G027082F04AtanArgument := by
  have hBridge1 : q11EdgeS002G027082F04U = N3.frac (34680527714149890336989) (5034145872028573805000) := rfl
  have hBridge2 : q11EdgeS002G027082Y = N3.frac (189242895510000000) (1006829174405714761) := rfl
  have hInt3 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (946214477550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (189242895510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34680527714149890336989 : Int) * 1006829174405714761 * (946214477550000000000 : Int) = (34680527714149890336989 : Int) * 5034145872028573805000 * (189242895510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G027082F04U / q11EdgeS002G027082Y) = N3.frac (34680527714149890336989) (946214477550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G027082F04AtanArgument = N3.frac (34680527714149890336989) (946214477550000000000) := rfl
  have hInt10 : (946214477550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (946214477550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34680527714149890336989 : Int) * 946214477550000000000 = (34680527714149890336989 : Int) * 946214477550000000000 := rfl
  have hBridge13 : (q11EdgeS002G027082F04U / q11EdgeS002G027082Y) = q11EdgeS002G027082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G027082F04LogK : Int := 6
def q11EdgeS002G027082F04LogDown : Rat := ((407974322209 : Rat) / 549755813888)
def q11EdgeS002G027082F04LogUp : Rat := ((815948644419 : Rat) / 1099511627776)
def q11EdgeS002G027082F04LogY : Rat := ((-141781491679 : Rat) / 957730136097)
theorem q11EdgeS002G027082F04LogK_exact : logRed q11EdgeS002G027082F04LogArgument = q11EdgeS002G027082F04LogK := by
  have hBridge1 : q11EdgeS002G027082F04LogArgument = N3.frac (1203634324369443837222040594739414675981586121) (25342624660862329788976982382332178025000000) := rfl
  have hInt2 : (25342624660862329788976982382332178025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-8438466172367050240756342031219785471699719 : Int) * 1203634324369443837222040594739414675981586121 + (400780411106235293627993041637489085069313738 : Int) * 25342624660862329788976982382332178025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G027082F04LogArgument.num = (1203634324369443837222040594739414675981586121 : Int) ∧ q11EdgeS002G027082F04LogArgument.den = (25342624660862329788976982382332178025000000 : Nat) := N3.canonical hInt2 (-8438466172367050240756342031219785471699719) (400780411106235293627993041637489085069313738) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1203634324369443837222040594739414675981586121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1203634324369443837222040594739414675981586121 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1203634324369443837222040594739414675981586121 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25342624660862329788976982382332178025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25342624660862329788976982382332178025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25342624660862329788976982382332178025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (810963989147594553247263436234629696800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1203634324369443837222040594739414675981586121 : Int) * 1 * (810963989147594553247263436234629696800000000 : Int) = (1203634324369443837222040594739414675981586121 : Int) * 25342624660862329788976982382332178025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G027082F04LogArgument / pow2z (5 : Int)) = N3.frac (1203634324369443837222040594739414675981586121) (810963989147594553247263436234629696800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (810963989147594553247263436234629696800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 810963989147594553247263436234629696799999999 rfl
  have hInt41 : (4 : Int) * 810963989147594553247263436234629696800000000 < (1203634324369443837222040594739414675981586121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 367047016517953298677068039279725240744758362 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G027082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G027082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G027082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1203634324369443837222040594739414675981586121 : Int) - (Nat.log2 25342624660862329788976982382332178025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G027082F04LogArgument (5) he hBridge42
theorem q11EdgeS002G027082F04LogDown_exact : rdn (q11EdgeS002G027082F04LogArgument / pow2z q11EdgeS002G027082F04LogK) = q11EdgeS002G027082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G027082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G027082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G027082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082F04LogArgument = N3.frac (1203634324369443837222040594739414675981586121) (25342624660862329788976982382332178025000000) := rfl
  have hInt10 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1621927978295189106494526872469259393600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1203634324369443837222040594739414675981586121 : Int) * 1 * (1621927978295189106494526872469259393600000000 : Int) = (1203634324369443837222040594739414675981586121 : Int) * 25342624660862329788976982382332178025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082F04LogArgument / pow2z q11EdgeS002G027082F04LogK) = N3.frac (1203634324369443837222040594739414675981586121) (1621927978295189106494526872469259393600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1621927978295189106494526872469259393600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (815948644418 : Int) * 1621927978295189106494526872469259393600000000 ≤ (1203634324369443837222040594739414675981586121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 926300164647590738719606349644661578239696896 rfl
  have hInt18 : (1203634324369443837222040594739414675981586121 : Int) * 1099511627776 < ((815948644418 : Int)+1) * 1621927978295189106494526872469259393600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 695627813647598367774920522824597815360303103 rfl
  have hBridge19 : (rdn (q11EdgeS002G027082F04LogArgument / pow2z q11EdgeS002G027082F04LogK)) = N3.frac (815948644418) 1099511627776 := root129_rdn_cert (815948644418 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G027082F04LogDown = N3.frac (407974322209) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (815948644418 : Int) * 549755813888 = (407974322209 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G027082F04LogArgument / pow2z q11EdgeS002G027082F04LogK)) = q11EdgeS002G027082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G027082F04LogUp_exact : rup (q11EdgeS002G027082F04LogArgument / pow2z q11EdgeS002G027082F04LogK) = q11EdgeS002G027082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G027082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G027082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G027082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082F04LogArgument = N3.frac (1203634324369443837222040594739414675981586121) (25342624660862329788976982382332178025000000) := rfl
  have hInt10 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1621927978295189106494526872469259393600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1203634324369443837222040594739414675981586121 : Int) * 1 * (1621927978295189106494526872469259393600000000 : Int) = (1203634324369443837222040594739414675981586121 : Int) * 25342624660862329788976982382332178025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082F04LogArgument / pow2z q11EdgeS002G027082F04LogK) = N3.frac (1203634324369443837222040594739414675981586121) (1621927978295189106494526872469259393600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1621927978295189106494526872469259393600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((815948644419 : Int)-1) * 1621927978295189106494526872469259393600000000 < (1203634324369443837222040594739414675981586121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 926300164647590738719606349644661578239696895 rfl
  have hInt18 : (1203634324369443837222040594739414675981586121 : Int) * 1099511627776 ≤ (815948644419 : Int) * 1621927978295189106494526872469259393600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 695627813647598367774920522824597815360303104 rfl
  have hBridge19 : (rup (q11EdgeS002G027082F04LogArgument / pow2z q11EdgeS002G027082F04LogK)) = N3.frac (815948644419) 1099511627776 := root129_rup_cert (815948644419 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G027082F04LogUp = N3.frac (815948644419) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (815948644419 : Int) * 1099511627776 = (815948644419 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G027082F04LogArgument / pow2z q11EdgeS002G027082F04LogK)) = q11EdgeS002G027082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G027082F04LogY_exact : logCoordinate q11EdgeS002G027082F04LogDown = q11EdgeS002G027082F04LogY := by
  have hBridge1 : q11EdgeS002G027082F04LogDown = N3.frac (407974322209) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((407974322209 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-141781491679 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G027082F04LogDown - (1 : Rat)) = N3.frac (-141781491679) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((407974322209 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (957730136097 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G027082F04LogDown + (1 : Rat)) = N3.frac (957730136097) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (957730136097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (957730136097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-141781491679 : Int) * 549755813888 * (957730136097 : Int) = (-141781491679 : Int) * 549755813888 * (957730136097 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G027082F04LogDown - (1 : Rat)) / (q11EdgeS002G027082F04LogDown + (1 : Rat))) = N3.frac (-141781491679) (957730136097) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G027082F04LogDown = ((q11EdgeS002G027082F04LogDown - (1 : Rat)) / (q11EdgeS002G027082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G027082F04LogDown = N3.frac (-141781491679) (957730136097) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G027082F04LogY = N3.frac (-141781491679) (957730136097) := rfl
  have hInt23 : (957730136097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (957730136097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-141781491679 : Int) * 957730136097 = (-141781491679 : Int) * 957730136097 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G027082F04LogDown = q11EdgeS002G027082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G027082F04LogH0 : Rat := ((3997190591446954755138097471102941030627678613193379591987490549452777357415100326987690896524756467951836595454125468916 : Rat) / 3967817716468968553942268554585225834770824323811164251570112986128007135354963107189464582170847148953897523627715225855)
def q11EdgeS002G027082F04LogH1 : Rat := ((1461192297755742537758360823413526970400155365048288988398535238743663970833425914908517953815221 : Rat) / 4325789735685700646566226864413909829403292256814475265832133472482198706341412863234640103628095)
def q11EdgeS002G027082F04LogH2 : Rat := ((958232719026285228870923420545824068216981733210852068843917051843853216 : Rat) / 4716057584927644180102827850646917332009597001635499853268536684521603455)
def q11EdgeS002G027082F04LogH3 : Rat := ((149449890359291569009063164576242960546206439305 : Rat) / 1028306991478309102506069433103386605328465894899)
def q11EdgeS002G027082F04LogH4 : Rat := ((126797963850822971388628 : Rat) / 1121079683274684396258611)
def q11EdgeS002G027082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G027082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G027082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G027082F04LogP1 : Rat := ((20101991382722346239041 : Rat) / 917247013588378142393409)
def q11EdgeS002G027082F04LogP2 : Rat := ((404090057551043465668566371978380677512599681 : Rat) / 841342083936798356595874990720952677086926641281)
def q11EdgeS002G027082F04LogP3 : Rat := ((8123014854734852705282791568115221991086469476840561004460966345921 : Rat) / 771718513897250865835008193742222836147024963903990885080306002921716929)
def q11EdgeS002G027082F04LogP4 : Rat := ((163288774611605620206625957778078587329402627618459132751738231133868877116286506961301761 : Rat) / 707856502203114651256291668722276153902356914751459588954349113678905242855867559438395653320961)
def q11EdgeS002G027082F04LogP5 : Rat := ((3282429540137787606794666907819026124923625544067148934952052857023732912524492531159562355035135094387840251201 : Rat) / 649279262694922127008734854386673318417043980260008695711473034093673894876266690267366931627956806192455958411807946049)
def q11EdgeS002G027082F04LogP6 : Rat := ((65983370330243080197568408855233239356846990652234794264839747559021781309970441095533445152488114344413275900079624101439759033338241 : Rat) / 595549464691781377745369169476800098783882246163725421258173998869139175125625021330097757836098648587942949075877252837647137936977813205191041)
theorem q11EdgeS002G027082F04LogH6_exact : hsum (q11EdgeS002G027082F04LogY ^ 2) 6 0 = q11EdgeS002G027082F04LogH6 := by
  have hBridge1 : q11EdgeS002G027082F04LogY = N3.frac (-141781491679) (957730136097) := rfl
  have hInt2 : (957730136097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957730136097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (917247013588378142393409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141781491679 : Int) * (-141781491679 : Int) * (917247013588378142393409 : Int) = (20101991382722346239041 : Int) * 957730136097 * 957730136097 := rfl
  have hBridge6 : (q11EdgeS002G027082F04LogY * q11EdgeS002G027082F04LogY) = N3.frac (20101991382722346239041) (917247013588378142393409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F04LogY ^ 2) = (q11EdgeS002G027082F04LogY * q11EdgeS002G027082F04LogY) := pow_two q11EdgeS002G027082F04LogY
  have hBridge8 : (q11EdgeS002G027082F04LogY ^ 2) = N3.frac (20101991382722346239041) (917247013588378142393409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G027082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G027082F04LogH5_exact : hsum (q11EdgeS002G027082F04LogY ^ 2) 5 1 = q11EdgeS002G027082F04LogH5 := by
  have hBridge1 : q11EdgeS002G027082F04LogY = N3.frac (-141781491679) (957730136097) := rfl
  have hInt2 : (957730136097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957730136097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (917247013588378142393409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141781491679 : Int) * (-141781491679 : Int) * (917247013588378142393409 : Int) = (20101991382722346239041 : Int) * 957730136097 * 957730136097 := rfl
  have hBridge6 : (q11EdgeS002G027082F04LogY * q11EdgeS002G027082F04LogY) = N3.frac (20101991382722346239041) (917247013588378142393409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F04LogY ^ 2) = (q11EdgeS002G027082F04LogY * q11EdgeS002G027082F04LogY) := pow_two q11EdgeS002G027082F04LogY
  have hBridge8 : (q11EdgeS002G027082F04LogY ^ 2) = N3.frac (20101991382722346239041) (917247013588378142393409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (917247013588378142393409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20101991382722346239041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 917247013588378142393409 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G027082F04LogY ^ 2) * q11EdgeS002G027082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G027082F04LogY ^ 2) * q11EdgeS002G027082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G027082F04LogY ^ 2) * q11EdgeS002G027082F04LogH6)) = q11EdgeS002G027082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082F04LogY ^ 2) 5 0 q11EdgeS002G027082F04LogH6 q11EdgeS002G027082F04LogH5 q11EdgeS002G027082F04LogH6_exact hBridge32
theorem q11EdgeS002G027082F04LogH4_exact : hsum (q11EdgeS002G027082F04LogY ^ 2) 4 2 = q11EdgeS002G027082F04LogH4 := by
  have hBridge1 : q11EdgeS002G027082F04LogY = N3.frac (-141781491679) (957730136097) := rfl
  have hInt2 : (957730136097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957730136097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (917247013588378142393409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141781491679 : Int) * (-141781491679 : Int) * (917247013588378142393409 : Int) = (20101991382722346239041 : Int) * 957730136097 * 957730136097 := rfl
  have hBridge6 : (q11EdgeS002G027082F04LogY * q11EdgeS002G027082F04LogY) = N3.frac (20101991382722346239041) (917247013588378142393409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F04LogY ^ 2) = (q11EdgeS002G027082F04LogY * q11EdgeS002G027082F04LogY) := pow_two q11EdgeS002G027082F04LogY
  have hBridge8 : (q11EdgeS002G027082F04LogY ^ 2) = N3.frac (20101991382722346239041) (917247013588378142393409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082F04LogH4 = N3.frac (126797963850822971388628) (1121079683274684396258611) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (917247013588378142393409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10089717149472159566327499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20101991382722346239041 : Int) * (1 : Int) * (10089717149472159566327499 : Int) = (20101991382722346239041 : Int) * 917247013588378142393409 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G027082F04LogY ^ 2) * q11EdgeS002G027082F04LogH5) = N3.frac (20101991382722346239041) (10089717149472159566327499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10089717149472159566327499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1121079683274684396258611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10089717149472159566327499 + (20101991382722346239041 : Int) * 9) * (1121079683274684396258611 : Int) = (126797963850822971388628 : Int) * 9 * 10089717149472159566327499 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G027082F04LogY ^ 2) * q11EdgeS002G027082F04LogH5)) = N3.frac (126797963850822971388628) (1121079683274684396258611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1121079683274684396258611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1121079683274684396258611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (126797963850822971388628 : Int) * 1121079683274684396258611 = (126797963850822971388628 : Int) * 1121079683274684396258611 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G027082F04LogY ^ 2) * q11EdgeS002G027082F04LogH5)) = q11EdgeS002G027082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082F04LogY ^ 2) 4 1 q11EdgeS002G027082F04LogH5 q11EdgeS002G027082F04LogH4 q11EdgeS002G027082F04LogH5_exact hBridge32
theorem q11EdgeS002G027082F04LogH3_exact : hsum (q11EdgeS002G027082F04LogY ^ 2) 3 3 = q11EdgeS002G027082F04LogH3 := by
  have hBridge1 : q11EdgeS002G027082F04LogY = N3.frac (-141781491679) (957730136097) := rfl
  have hInt2 : (957730136097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957730136097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (917247013588378142393409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141781491679 : Int) * (-141781491679 : Int) * (917247013588378142393409 : Int) = (20101991382722346239041 : Int) * 957730136097 * 957730136097 := rfl
  have hBridge6 : (q11EdgeS002G027082F04LogY * q11EdgeS002G027082F04LogY) = N3.frac (20101991382722346239041) (917247013588378142393409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F04LogY ^ 2) = (q11EdgeS002G027082F04LogY * q11EdgeS002G027082F04LogY) := pow_two q11EdgeS002G027082F04LogY
  have hBridge8 : (q11EdgeS002G027082F04LogY ^ 2) = N3.frac (20101991382722346239041) (917247013588378142393409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082F04LogH3 = N3.frac (149449890359291569009063164576242960546206439305) (1028306991478309102506069433103386605328465894899) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082F04LogH4 = N3.frac (126797963850822971388628) (1121079683274684396258611) := rfl
  have hInt19 : (917247013588378142393409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1121079683274684396258611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1028306991478309102506069433103386605328465894899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20101991382722346239041 : Int) * (126797963850822971388628 : Int) * (1028306991478309102506069433103386605328465894899 : Int) = (2548891576675982936767531275759159784997025748 : Int) * 917247013588378142393409 * 1121079683274684396258611 := rfl
  have hBridge23 : ((q11EdgeS002G027082F04LogY ^ 2) * q11EdgeS002G027082F04LogH4) = N3.frac (2548891576675982936767531275759159784997025748) (1028306991478309102506069433103386605328465894899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1028306991478309102506069433103386605328465894899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1028306991478309102506069433103386605328465894899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1028306991478309102506069433103386605328465894899 + (2548891576675982936767531275759159784997025748 : Int) * 7) * (1028306991478309102506069433103386605328465894899 : Int) = (149449890359291569009063164576242960546206439305 : Int) * 7 * 1028306991478309102506069433103386605328465894899 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G027082F04LogY ^ 2) * q11EdgeS002G027082F04LogH4)) = N3.frac (149449890359291569009063164576242960546206439305) (1028306991478309102506069433103386605328465894899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1028306991478309102506069433103386605328465894899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1028306991478309102506069433103386605328465894899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (149449890359291569009063164576242960546206439305 : Int) * 1028306991478309102506069433103386605328465894899 = (149449890359291569009063164576242960546206439305 : Int) * 1028306991478309102506069433103386605328465894899 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G027082F04LogY ^ 2) * q11EdgeS002G027082F04LogH4)) = q11EdgeS002G027082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082F04LogY ^ 2) 3 2 q11EdgeS002G027082F04LogH4 q11EdgeS002G027082F04LogH3 q11EdgeS002G027082F04LogH4_exact hBridge32
theorem q11EdgeS002G027082F04LogH2_exact : hsum (q11EdgeS002G027082F04LogY ^ 2) 2 4 = q11EdgeS002G027082F04LogH2 := by
  have hBridge1 : q11EdgeS002G027082F04LogY = N3.frac (-141781491679) (957730136097) := rfl
  have hInt2 : (957730136097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957730136097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (917247013588378142393409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141781491679 : Int) * (-141781491679 : Int) * (917247013588378142393409 : Int) = (20101991382722346239041 : Int) * 957730136097 * 957730136097 := rfl
  have hBridge6 : (q11EdgeS002G027082F04LogY * q11EdgeS002G027082F04LogY) = N3.frac (20101991382722346239041) (917247013588378142393409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F04LogY ^ 2) = (q11EdgeS002G027082F04LogY * q11EdgeS002G027082F04LogY) := pow_two q11EdgeS002G027082F04LogY
  have hBridge8 : (q11EdgeS002G027082F04LogY ^ 2) = N3.frac (20101991382722346239041) (917247013588378142393409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082F04LogH2 = N3.frac (958232719026285228870923420545824068216981733210852068843917051843853216) (4716057584927644180102827850646917332009597001635499853268536684521603455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082F04LogH3 = N3.frac (149449890359291569009063164576242960546206439305) (1028306991478309102506069433103386605328465894899) := rfl
  have hInt19 : (917247013588378142393409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1028306991478309102506069433103386605328465894899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (943211516985528836020565570129383466401919400327099970653707336904320691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20101991382722346239041 : Int) * (149449890359291569009063164576242960546206439305 : Int) * (943211516985528836020565570129383466401919400327099970653707336904320691 : Int) = (3004240408151278570071570083288120363012466576750419638041942987906505 : Int) * 917247013588378142393409 * 1028306991478309102506069433103386605328465894899 := rfl
  have hBridge23 : ((q11EdgeS002G027082F04LogY ^ 2) * q11EdgeS002G027082F04LogH3) = N3.frac (3004240408151278570071570083288120363012466576750419638041942987906505) (943211516985528836020565570129383466401919400327099970653707336904320691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (943211516985528836020565570129383466401919400327099970653707336904320691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4716057584927644180102827850646917332009597001635499853268536684521603455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 943211516985528836020565570129383466401919400327099970653707336904320691 + (3004240408151278570071570083288120363012466576750419638041942987906505 : Int) * 5) * (4716057584927644180102827850646917332009597001635499853268536684521603455 : Int) = (958232719026285228870923420545824068216981733210852068843917051843853216 : Int) * 5 * 943211516985528836020565570129383466401919400327099970653707336904320691 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G027082F04LogY ^ 2) * q11EdgeS002G027082F04LogH3)) = N3.frac (958232719026285228870923420545824068216981733210852068843917051843853216) (4716057584927644180102827850646917332009597001635499853268536684521603455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4716057584927644180102827850646917332009597001635499853268536684521603455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4716057584927644180102827850646917332009597001635499853268536684521603455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (958232719026285228870923420545824068216981733210852068843917051843853216 : Int) * 4716057584927644180102827850646917332009597001635499853268536684521603455 = (958232719026285228870923420545824068216981733210852068843917051843853216 : Int) * 4716057584927644180102827850646917332009597001635499853268536684521603455 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G027082F04LogY ^ 2) * q11EdgeS002G027082F04LogH3)) = q11EdgeS002G027082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082F04LogY ^ 2) 2 3 q11EdgeS002G027082F04LogH3 q11EdgeS002G027082F04LogH2 q11EdgeS002G027082F04LogH3_exact hBridge32
theorem q11EdgeS002G027082F04LogH1_exact : hsum (q11EdgeS002G027082F04LogY ^ 2) 1 5 = q11EdgeS002G027082F04LogH1 := by
  have hBridge1 : q11EdgeS002G027082F04LogY = N3.frac (-141781491679) (957730136097) := rfl
  have hInt2 : (957730136097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957730136097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (917247013588378142393409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141781491679 : Int) * (-141781491679 : Int) * (917247013588378142393409 : Int) = (20101991382722346239041 : Int) * 957730136097 * 957730136097 := rfl
  have hBridge6 : (q11EdgeS002G027082F04LogY * q11EdgeS002G027082F04LogY) = N3.frac (20101991382722346239041) (917247013588378142393409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F04LogY ^ 2) = (q11EdgeS002G027082F04LogY * q11EdgeS002G027082F04LogY) := pow_two q11EdgeS002G027082F04LogY
  have hBridge8 : (q11EdgeS002G027082F04LogY ^ 2) = N3.frac (20101991382722346239041) (917247013588378142393409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082F04LogH1 = N3.frac (1461192297755742537758360823413526970400155365048288988398535238743663970833425914908517953815221) (4325789735685700646566226864413909829403292256814475265832133472482198706341412863234640103628095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082F04LogH2 = N3.frac (958232719026285228870923420545824068216981733210852068843917051843853216) (4716057584927644180102827850646917332009597001635499853268536684521603455) := rfl
  have hInt19 : (917247013588378142393409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4716057584927644180102827850646917332009597001635499853268536684521603455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4325789735685700646566226864413909829403292256814475265832133472482198706341412863234640103628095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20101991382722346239041 : Int) * (958232719026285228870923420545824068216981733210852068843917051843853216 : Int) * (4325789735685700646566226864413909829403292256814475265832133472482198706341412863234640103628095 : Int) = (19262385860508988902951868608890360599057946110130566454490747916264402052954960496971252605856 : Int) * 917247013588378142393409 * 4716057584927644180102827850646917332009597001635499853268536684521603455 := rfl
  have hBridge23 : ((q11EdgeS002G027082F04LogY ^ 2) * q11EdgeS002G027082F04LogH2) = N3.frac (19262385860508988902951868608890360599057946110130566454490747916264402052954960496971252605856) (4325789735685700646566226864413909829403292256814475265832133472482198706341412863234640103628095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4325789735685700646566226864413909829403292256814475265832133472482198706341412863234640103628095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4325789735685700646566226864413909829403292256814475265832133472482198706341412863234640103628095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4325789735685700646566226864413909829403292256814475265832133472482198706341412863234640103628095 + (19262385860508988902951868608890360599057946110130566454490747916264402052954960496971252605856 : Int) * 3) * (4325789735685700646566226864413909829403292256814475265832133472482198706341412863234640103628095 : Int) = (1461192297755742537758360823413526970400155365048288988398535238743663970833425914908517953815221 : Int) * 3 * 4325789735685700646566226864413909829403292256814475265832133472482198706341412863234640103628095 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G027082F04LogY ^ 2) * q11EdgeS002G027082F04LogH2)) = N3.frac (1461192297755742537758360823413526970400155365048288988398535238743663970833425914908517953815221) (4325789735685700646566226864413909829403292256814475265832133472482198706341412863234640103628095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4325789735685700646566226864413909829403292256814475265832133472482198706341412863234640103628095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4325789735685700646566226864413909829403292256814475265832133472482198706341412863234640103628095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1461192297755742537758360823413526970400155365048288988398535238743663970833425914908517953815221 : Int) * 4325789735685700646566226864413909829403292256814475265832133472482198706341412863234640103628095 = (1461192297755742537758360823413526970400155365048288988398535238743663970833425914908517953815221 : Int) * 4325789735685700646566226864413909829403292256814475265832133472482198706341412863234640103628095 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G027082F04LogY ^ 2) * q11EdgeS002G027082F04LogH2)) = q11EdgeS002G027082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082F04LogY ^ 2) 1 4 q11EdgeS002G027082F04LogH2 q11EdgeS002G027082F04LogH1 q11EdgeS002G027082F04LogH2_exact hBridge32
theorem q11EdgeS002G027082F04LogH0_exact : hsum (q11EdgeS002G027082F04LogY ^ 2) 0 6 = q11EdgeS002G027082F04LogH0 := by
  have hBridge1 : q11EdgeS002G027082F04LogY = N3.frac (-141781491679) (957730136097) := rfl
  have hInt2 : (957730136097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957730136097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (917247013588378142393409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141781491679 : Int) * (-141781491679 : Int) * (917247013588378142393409 : Int) = (20101991382722346239041 : Int) * 957730136097 * 957730136097 := rfl
  have hBridge6 : (q11EdgeS002G027082F04LogY * q11EdgeS002G027082F04LogY) = N3.frac (20101991382722346239041) (917247013588378142393409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F04LogY ^ 2) = (q11EdgeS002G027082F04LogY * q11EdgeS002G027082F04LogY) := pow_two q11EdgeS002G027082F04LogY
  have hBridge8 : (q11EdgeS002G027082F04LogY ^ 2) = N3.frac (20101991382722346239041) (917247013588378142393409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082F04LogH0 = N3.frac (3997190591446954755138097471102941030627678613193379591987490549452777357415100326987690896524756467951836595454125468916) (3967817716468968553942268554585225834770824323811164251570112986128007135354963107189464582170847148953897523627715225855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082F04LogH1 = N3.frac (1461192297755742537758360823413526970400155365048288988398535238743663970833425914908517953815221) (4325789735685700646566226864413909829403292256814475265832133472482198706341412863234640103628095) := rfl
  have hInt19 : (917247013588378142393409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4325789735685700646566226864413909829403292256814475265832133472482198706341412863234640103628095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3967817716468968553942268554585225834770824323811164251570112986128007135354963107189464582170847148953897523627715225855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20101991382722346239041 : Int) * (1461192297755742537758360823413526970400155365048288988398535238743663970833425914908517953815221 : Int) * (3967817716468968553942268554585225834770824323811164251570112986128007135354963107189464582170847148953897523627715225855 : Int) = (29372874977986201195828916517715195856854289382215340417377563324770222060137219798226314353909318997939071826410243061 : Int) * 917247013588378142393409 * 4325789735685700646566226864413909829403292256814475265832133472482198706341412863234640103628095 := rfl
  have hBridge23 : ((q11EdgeS002G027082F04LogY ^ 2) * q11EdgeS002G027082F04LogH1) = N3.frac (29372874977986201195828916517715195856854289382215340417377563324770222060137219798226314353909318997939071826410243061) (3967817716468968553942268554585225834770824323811164251570112986128007135354963107189464582170847148953897523627715225855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3967817716468968553942268554585225834770824323811164251570112986128007135354963107189464582170847148953897523627715225855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3967817716468968553942268554585225834770824323811164251570112986128007135354963107189464582170847148953897523627715225855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3967817716468968553942268554585225834770824323811164251570112986128007135354963107189464582170847148953897523627715225855 + (29372874977986201195828916517715195856854289382215340417377563324770222060137219798226314353909318997939071826410243061 : Int) * 1) * (3967817716468968553942268554585225834770824323811164251570112986128007135354963107189464582170847148953897523627715225855 : Int) = (3997190591446954755138097471102941030627678613193379591987490549452777357415100326987690896524756467951836595454125468916 : Int) * 1 * 3967817716468968553942268554585225834770824323811164251570112986128007135354963107189464582170847148953897523627715225855 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G027082F04LogY ^ 2) * q11EdgeS002G027082F04LogH1)) = N3.frac (3997190591446954755138097471102941030627678613193379591987490549452777357415100326987690896524756467951836595454125468916) (3967817716468968553942268554585225834770824323811164251570112986128007135354963107189464582170847148953897523627715225855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3967817716468968553942268554585225834770824323811164251570112986128007135354963107189464582170847148953897523627715225855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3967817716468968553942268554585225834770824323811164251570112986128007135354963107189464582170847148953897523627715225855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3997190591446954755138097471102941030627678613193379591987490549452777357415100326987690896524756467951836595454125468916 : Int) * 3967817716468968553942268554585225834770824323811164251570112986128007135354963107189464582170847148953897523627715225855 = (3997190591446954755138097471102941030627678613193379591987490549452777357415100326987690896524756467951836595454125468916 : Int) * 3967817716468968553942268554585225834770824323811164251570112986128007135354963107189464582170847148953897523627715225855 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G027082F04LogY ^ 2) * q11EdgeS002G027082F04LogH1)) = q11EdgeS002G027082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082F04LogY ^ 2) 0 5 q11EdgeS002G027082F04LogH1 q11EdgeS002G027082F04LogH0 q11EdgeS002G027082F04LogH1_exact hBridge32
theorem q11EdgeS002G027082F04LogP0_exact : (q11EdgeS002G027082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G027082F04LogP0 := by
  have hBridge1 : q11EdgeS002G027082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G027082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G027082F04LogP1_exact : (q11EdgeS002G027082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G027082F04LogP1 := by
  have hBridge1 : q11EdgeS002G027082F04LogP1 = N3.frac (20101991382722346239041) (917247013588378142393409) := rfl
  have hBridge2 : q11EdgeS002G027082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G027082F04LogY = N3.frac (-141781491679) (957730136097) := rfl
  have hInt4 : (957730136097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957730136097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (917247013588378142393409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-141781491679 : Int) * (-141781491679 : Int) * (917247013588378142393409 : Int) = (20101991382722346239041 : Int) * 957730136097 * 957730136097 := rfl
  have hBridge8 : (q11EdgeS002G027082F04LogY * q11EdgeS002G027082F04LogY) = N3.frac (20101991382722346239041) (917247013588378142393409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082F04LogY ^ 2) = (q11EdgeS002G027082F04LogY * q11EdgeS002G027082F04LogY) := pow_two q11EdgeS002G027082F04LogY
  have hBridge10 : (q11EdgeS002G027082F04LogY ^ 2) = N3.frac (20101991382722346239041) (917247013588378142393409) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (917247013588378142393409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (917247013588378142393409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (20101991382722346239041 : Int) * (917247013588378142393409 : Int) = (20101991382722346239041 : Int) * 1 * 917247013588378142393409 := rfl
  have hBridge15 : (q11EdgeS002G027082F04LogP0 * (q11EdgeS002G027082F04LogY ^ 2)) = N3.frac (20101991382722346239041) (917247013588378142393409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (917247013588378142393409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (917247013588378142393409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20101991382722346239041 : Int) * 917247013588378142393409 = (20101991382722346239041 : Int) * 917247013588378142393409 := rfl
  have hBridge19 : (q11EdgeS002G027082F04LogP0 * (q11EdgeS002G027082F04LogY ^ 2)) = q11EdgeS002G027082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082F04LogY ^ 2) 0 q11EdgeS002G027082F04LogP0 q11EdgeS002G027082F04LogP1 q11EdgeS002G027082F04LogP0_exact hBridge19
theorem q11EdgeS002G027082F04LogP2_exact : (q11EdgeS002G027082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G027082F04LogP2 := by
  have hBridge1 : q11EdgeS002G027082F04LogP2 = N3.frac (404090057551043465668566371978380677512599681) (841342083936798356595874990720952677086926641281) := rfl
  have hBridge2 : q11EdgeS002G027082F04LogP1 = N3.frac (20101991382722346239041) (917247013588378142393409) := rfl
  have hBridge3 : q11EdgeS002G027082F04LogY = N3.frac (-141781491679) (957730136097) := rfl
  have hInt4 : (957730136097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957730136097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (917247013588378142393409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-141781491679 : Int) * (-141781491679 : Int) * (917247013588378142393409 : Int) = (20101991382722346239041 : Int) * 957730136097 * 957730136097 := rfl
  have hBridge8 : (q11EdgeS002G027082F04LogY * q11EdgeS002G027082F04LogY) = N3.frac (20101991382722346239041) (917247013588378142393409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082F04LogY ^ 2) = (q11EdgeS002G027082F04LogY * q11EdgeS002G027082F04LogY) := pow_two q11EdgeS002G027082F04LogY
  have hBridge10 : (q11EdgeS002G027082F04LogY ^ 2) = N3.frac (20101991382722346239041) (917247013588378142393409) := hBridge9.trans hBridge8
  have hInt11 : (917247013588378142393409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (917247013588378142393409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (841342083936798356595874990720952677086926641281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20101991382722346239041 : Int) * (20101991382722346239041 : Int) * (841342083936798356595874990720952677086926641281 : Int) = (404090057551043465668566371978380677512599681 : Int) * 917247013588378142393409 * 917247013588378142393409 := rfl
  have hBridge15 : (q11EdgeS002G027082F04LogP1 * (q11EdgeS002G027082F04LogY ^ 2)) = N3.frac (404090057551043465668566371978380677512599681) (841342083936798356595874990720952677086926641281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (841342083936798356595874990720952677086926641281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (841342083936798356595874990720952677086926641281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (404090057551043465668566371978380677512599681 : Int) * 841342083936798356595874990720952677086926641281 = (404090057551043465668566371978380677512599681 : Int) * 841342083936798356595874990720952677086926641281 := rfl
  have hBridge19 : (q11EdgeS002G027082F04LogP1 * (q11EdgeS002G027082F04LogY ^ 2)) = q11EdgeS002G027082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082F04LogY ^ 2) 1 q11EdgeS002G027082F04LogP1 q11EdgeS002G027082F04LogP2 q11EdgeS002G027082F04LogP1_exact hBridge19
theorem q11EdgeS002G027082F04LogP3_exact : (q11EdgeS002G027082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G027082F04LogP3 := by
  have hBridge1 : q11EdgeS002G027082F04LogP3 = N3.frac (8123014854734852705282791568115221991086469476840561004460966345921) (771718513897250865835008193742222836147024963903990885080306002921716929) := rfl
  have hBridge2 : q11EdgeS002G027082F04LogP2 = N3.frac (404090057551043465668566371978380677512599681) (841342083936798356595874990720952677086926641281) := rfl
  have hBridge3 : q11EdgeS002G027082F04LogY = N3.frac (-141781491679) (957730136097) := rfl
  have hInt4 : (957730136097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957730136097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (917247013588378142393409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-141781491679 : Int) * (-141781491679 : Int) * (917247013588378142393409 : Int) = (20101991382722346239041 : Int) * 957730136097 * 957730136097 := rfl
  have hBridge8 : (q11EdgeS002G027082F04LogY * q11EdgeS002G027082F04LogY) = N3.frac (20101991382722346239041) (917247013588378142393409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082F04LogY ^ 2) = (q11EdgeS002G027082F04LogY * q11EdgeS002G027082F04LogY) := pow_two q11EdgeS002G027082F04LogY
  have hBridge10 : (q11EdgeS002G027082F04LogY ^ 2) = N3.frac (20101991382722346239041) (917247013588378142393409) := hBridge9.trans hBridge8
  have hInt11 : (841342083936798356595874990720952677086926641281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (917247013588378142393409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (771718513897250865835008193742222836147024963903990885080306002921716929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (404090057551043465668566371978380677512599681 : Int) * (20101991382722346239041 : Int) * (771718513897250865835008193742222836147024963903990885080306002921716929 : Int) = (8123014854734852705282791568115221991086469476840561004460966345921 : Int) * 841342083936798356595874990720952677086926641281 * 917247013588378142393409 := rfl
  have hBridge15 : (q11EdgeS002G027082F04LogP2 * (q11EdgeS002G027082F04LogY ^ 2)) = N3.frac (8123014854734852705282791568115221991086469476840561004460966345921) (771718513897250865835008193742222836147024963903990885080306002921716929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (771718513897250865835008193742222836147024963903990885080306002921716929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (771718513897250865835008193742222836147024963903990885080306002921716929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8123014854734852705282791568115221991086469476840561004460966345921 : Int) * 771718513897250865835008193742222836147024963903990885080306002921716929 = (8123014854734852705282791568115221991086469476840561004460966345921 : Int) * 771718513897250865835008193742222836147024963903990885080306002921716929 := rfl
  have hBridge19 : (q11EdgeS002G027082F04LogP2 * (q11EdgeS002G027082F04LogY ^ 2)) = q11EdgeS002G027082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082F04LogY ^ 2) 2 q11EdgeS002G027082F04LogP2 q11EdgeS002G027082F04LogP3 q11EdgeS002G027082F04LogP2_exact hBridge19
theorem q11EdgeS002G027082F04LogP4_exact : (q11EdgeS002G027082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G027082F04LogP4 := by
  have hBridge1 : q11EdgeS002G027082F04LogP4 = N3.frac (163288774611605620206625957778078587329402627618459132751738231133868877116286506961301761) (707856502203114651256291668722276153902356914751459588954349113678905242855867559438395653320961) := rfl
  have hBridge2 : q11EdgeS002G027082F04LogP3 = N3.frac (8123014854734852705282791568115221991086469476840561004460966345921) (771718513897250865835008193742222836147024963903990885080306002921716929) := rfl
  have hBridge3 : q11EdgeS002G027082F04LogY = N3.frac (-141781491679) (957730136097) := rfl
  have hInt4 : (957730136097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957730136097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (917247013588378142393409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-141781491679 : Int) * (-141781491679 : Int) * (917247013588378142393409 : Int) = (20101991382722346239041 : Int) * 957730136097 * 957730136097 := rfl
  have hBridge8 : (q11EdgeS002G027082F04LogY * q11EdgeS002G027082F04LogY) = N3.frac (20101991382722346239041) (917247013588378142393409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082F04LogY ^ 2) = (q11EdgeS002G027082F04LogY * q11EdgeS002G027082F04LogY) := pow_two q11EdgeS002G027082F04LogY
  have hBridge10 : (q11EdgeS002G027082F04LogY ^ 2) = N3.frac (20101991382722346239041) (917247013588378142393409) := hBridge9.trans hBridge8
  have hInt11 : (771718513897250865835008193742222836147024963903990885080306002921716929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (917247013588378142393409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (707856502203114651256291668722276153902356914751459588954349113678905242855867559438395653320961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8123014854734852705282791568115221991086469476840561004460966345921 : Int) * (20101991382722346239041 : Int) * (707856502203114651256291668722276153902356914751459588954349113678905242855867559438395653320961 : Int) = (163288774611605620206625957778078587329402627618459132751738231133868877116286506961301761 : Int) * 771718513897250865835008193742222836147024963903990885080306002921716929 * 917247013588378142393409 := rfl
  have hBridge15 : (q11EdgeS002G027082F04LogP3 * (q11EdgeS002G027082F04LogY ^ 2)) = N3.frac (163288774611605620206625957778078587329402627618459132751738231133868877116286506961301761) (707856502203114651256291668722276153902356914751459588954349113678905242855867559438395653320961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (707856502203114651256291668722276153902356914751459588954349113678905242855867559438395653320961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (707856502203114651256291668722276153902356914751459588954349113678905242855867559438395653320961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (163288774611605620206625957778078587329402627618459132751738231133868877116286506961301761 : Int) * 707856502203114651256291668722276153902356914751459588954349113678905242855867559438395653320961 = (163288774611605620206625957778078587329402627618459132751738231133868877116286506961301761 : Int) * 707856502203114651256291668722276153902356914751459588954349113678905242855867559438395653320961 := rfl
  have hBridge19 : (q11EdgeS002G027082F04LogP3 * (q11EdgeS002G027082F04LogY ^ 2)) = q11EdgeS002G027082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082F04LogY ^ 2) 3 q11EdgeS002G027082F04LogP3 q11EdgeS002G027082F04LogP4 q11EdgeS002G027082F04LogP3_exact hBridge19
theorem q11EdgeS002G027082F04LogP5_exact : (q11EdgeS002G027082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G027082F04LogP5 := by
  have hBridge1 : q11EdgeS002G027082F04LogP5 = N3.frac (3282429540137787606794666907819026124923625544067148934952052857023732912524492531159562355035135094387840251201) (649279262694922127008734854386673318417043980260008695711473034093673894876266690267366931627956806192455958411807946049) := rfl
  have hBridge2 : q11EdgeS002G027082F04LogP4 = N3.frac (163288774611605620206625957778078587329402627618459132751738231133868877116286506961301761) (707856502203114651256291668722276153902356914751459588954349113678905242855867559438395653320961) := rfl
  have hBridge3 : q11EdgeS002G027082F04LogY = N3.frac (-141781491679) (957730136097) := rfl
  have hInt4 : (957730136097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957730136097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (917247013588378142393409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-141781491679 : Int) * (-141781491679 : Int) * (917247013588378142393409 : Int) = (20101991382722346239041 : Int) * 957730136097 * 957730136097 := rfl
  have hBridge8 : (q11EdgeS002G027082F04LogY * q11EdgeS002G027082F04LogY) = N3.frac (20101991382722346239041) (917247013588378142393409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082F04LogY ^ 2) = (q11EdgeS002G027082F04LogY * q11EdgeS002G027082F04LogY) := pow_two q11EdgeS002G027082F04LogY
  have hBridge10 : (q11EdgeS002G027082F04LogY ^ 2) = N3.frac (20101991382722346239041) (917247013588378142393409) := hBridge9.trans hBridge8
  have hInt11 : (707856502203114651256291668722276153902356914751459588954349113678905242855867559438395653320961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (917247013588378142393409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (649279262694922127008734854386673318417043980260008695711473034093673894876266690267366931627956806192455958411807946049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (163288774611605620206625957778078587329402627618459132751738231133868877116286506961301761 : Int) * (20101991382722346239041 : Int) * (649279262694922127008734854386673318417043980260008695711473034093673894876266690267366931627956806192455958411807946049 : Int) = (3282429540137787606794666907819026124923625544067148934952052857023732912524492531159562355035135094387840251201 : Int) * 707856502203114651256291668722276153902356914751459588954349113678905242855867559438395653320961 * 917247013588378142393409 := rfl
  have hBridge15 : (q11EdgeS002G027082F04LogP4 * (q11EdgeS002G027082F04LogY ^ 2)) = N3.frac (3282429540137787606794666907819026124923625544067148934952052857023732912524492531159562355035135094387840251201) (649279262694922127008734854386673318417043980260008695711473034093673894876266690267366931627956806192455958411807946049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (649279262694922127008734854386673318417043980260008695711473034093673894876266690267366931627956806192455958411807946049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (649279262694922127008734854386673318417043980260008695711473034093673894876266690267366931627956806192455958411807946049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3282429540137787606794666907819026124923625544067148934952052857023732912524492531159562355035135094387840251201 : Int) * 649279262694922127008734854386673318417043980260008695711473034093673894876266690267366931627956806192455958411807946049 = (3282429540137787606794666907819026124923625544067148934952052857023732912524492531159562355035135094387840251201 : Int) * 649279262694922127008734854386673318417043980260008695711473034093673894876266690267366931627956806192455958411807946049 := rfl
  have hBridge19 : (q11EdgeS002G027082F04LogP4 * (q11EdgeS002G027082F04LogY ^ 2)) = q11EdgeS002G027082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082F04LogY ^ 2) 4 q11EdgeS002G027082F04LogP4 q11EdgeS002G027082F04LogP5 q11EdgeS002G027082F04LogP4_exact hBridge19
theorem q11EdgeS002G027082F04LogP6_exact : (q11EdgeS002G027082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G027082F04LogP6 := by
  have hBridge1 : q11EdgeS002G027082F04LogP6 = N3.frac (65983370330243080197568408855233239356846990652234794264839747559021781309970441095533445152488114344413275900079624101439759033338241) (595549464691781377745369169476800098783882246163725421258173998869139175125625021330097757836098648587942949075877252837647137936977813205191041) := rfl
  have hBridge2 : q11EdgeS002G027082F04LogP5 = N3.frac (3282429540137787606794666907819026124923625544067148934952052857023732912524492531159562355035135094387840251201) (649279262694922127008734854386673318417043980260008695711473034093673894876266690267366931627956806192455958411807946049) := rfl
  have hBridge3 : q11EdgeS002G027082F04LogY = N3.frac (-141781491679) (957730136097) := rfl
  have hInt4 : (957730136097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957730136097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (917247013588378142393409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-141781491679 : Int) * (-141781491679 : Int) * (917247013588378142393409 : Int) = (20101991382722346239041 : Int) * 957730136097 * 957730136097 := rfl
  have hBridge8 : (q11EdgeS002G027082F04LogY * q11EdgeS002G027082F04LogY) = N3.frac (20101991382722346239041) (917247013588378142393409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082F04LogY ^ 2) = (q11EdgeS002G027082F04LogY * q11EdgeS002G027082F04LogY) := pow_two q11EdgeS002G027082F04LogY
  have hBridge10 : (q11EdgeS002G027082F04LogY ^ 2) = N3.frac (20101991382722346239041) (917247013588378142393409) := hBridge9.trans hBridge8
  have hInt11 : (649279262694922127008734854386673318417043980260008695711473034093673894876266690267366931627956806192455958411807946049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (917247013588378142393409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (595549464691781377745369169476800098783882246163725421258173998869139175125625021330097757836098648587942949075877252837647137936977813205191041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3282429540137787606794666907819026124923625544067148934952052857023732912524492531159562355035135094387840251201 : Int) * (20101991382722346239041 : Int) * (595549464691781377745369169476800098783882246163725421258173998869139175125625021330097757836098648587942949075877252837647137936977813205191041 : Int) = (65983370330243080197568408855233239356846990652234794264839747559021781309970441095533445152488114344413275900079624101439759033338241 : Int) * 649279262694922127008734854386673318417043980260008695711473034093673894876266690267366931627956806192455958411807946049 * 917247013588378142393409 := rfl
  have hBridge15 : (q11EdgeS002G027082F04LogP5 * (q11EdgeS002G027082F04LogY ^ 2)) = N3.frac (65983370330243080197568408855233239356846990652234794264839747559021781309970441095533445152488114344413275900079624101439759033338241) (595549464691781377745369169476800098783882246163725421258173998869139175125625021330097757836098648587942949075877252837647137936977813205191041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (595549464691781377745369169476800098783882246163725421258173998869139175125625021330097757836098648587942949075877252837647137936977813205191041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (595549464691781377745369169476800098783882246163725421258173998869139175125625021330097757836098648587942949075877252837647137936977813205191041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (65983370330243080197568408855233239356846990652234794264839747559021781309970441095533445152488114344413275900079624101439759033338241 : Int) * 595549464691781377745369169476800098783882246163725421258173998869139175125625021330097757836098648587942949075877252837647137936977813205191041 = (65983370330243080197568408855233239356846990652234794264839747559021781309970441095533445152488114344413275900079624101439759033338241 : Int) * 595549464691781377745369169476800098783882246163725421258173998869139175125625021330097757836098648587942949075877252837647137936977813205191041 := rfl
  have hBridge19 : (q11EdgeS002G027082F04LogP5 * (q11EdgeS002G027082F04LogY ^ 2)) = q11EdgeS002G027082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082F04LogY ^ 2) 5 q11EdgeS002G027082F04LogP5 q11EdgeS002G027082F04LogP6 q11EdgeS002G027082F04LogP5_exact hBridge19
def q11EdgeS002G027082F04LogPositive : QI := ⟨((4244789010395 : Rat) / 1099511627776), ((4244789010471 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G027082F04LogPositive_exact : logPos q11EdgeS002G027082F04LogArgument q11EdgeS002G027082F04LogK = q11EdgeS002G027082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G027082F04LogArgument q11EdgeS002G027082F04LogK q11EdgeS002G027082F04LogDown q11EdgeS002G027082F04LogUp q11EdgeS002G027082F04LogY q11EdgeS002G027082F04LogH0 q11EdgeS002G027082F04LogP6 q11EdgeS002G027082F04LogPositive
    q11EdgeS002G027082F04LogDown_exact q11EdgeS002G027082F04LogUp_exact q11EdgeS002G027082F04LogY_exact q11EdgeS002G027082F04LogH0_exact q11EdgeS002G027082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082F04LogDown = N3.frac (407974322209) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G027082F04LogUp = N3.frac (815948644419) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G027082F04LogY = N3.frac (-141781491679) (957730136097) := rfl
  have hBridge7 : q11EdgeS002G027082F04LogH0 = N3.frac (3997190591446954755138097471102941030627678613193379591987490549452777357415100326987690896524756467951836595454125468916) (3967817716468968553942268554585225834770824323811164251570112986128007135354963107189464582170847148953897523627715225855) := rfl
  have hBridge8 : q11EdgeS002G027082F04LogP6 = N3.frac (65983370330243080197568408855233239356846990652234794264839747559021781309970441095533445152488114344413275900079624101439759033338241) (595549464691781377745369169476800098783882246163725421258173998869139175125625021330097757836098648587942949075877252837647137936977813205191041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (407974322209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 407974322208 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G027082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (957730136097 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 957730136096 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-141781491679 : Int) * 1 < (0 : Int) * 957730136097 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141781491678 rfl
  have hBridge16 : q11EdgeS002G027082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G027082F04LogY) = N3.frac (141781491679) (957730136097) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-141781491679) (957730136097))
  have hInt18 : (957730136097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3967817716468968553942268554585225834770824323811164251570112986128007135354963107189464582170847148953897523627715225855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3800098601601913011444342148663831812120542014448544336384265456142043346806895917052979913447046679673400706482562976419268243187935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-141781491679 : Int) * (3997190591446954755138097471102941030627678613193379591987490549452777357415100326987690896524756467951836595454125468916 : Int) * (3800098601601913011444342148663831812120542014448544336384265456142043346806895917052979913447046679673400706482562976419268243187935 : Int) = (-566727644580613504185501649095072576686365899443563408239262806409330090903788655959755475981048809178414750431146779397335827149964 : Int) * 957730136097 * 3967817716468968553942268554585225834770824323811164251570112986128007135354963107189464582170847148953897523627715225855 := rfl
  have hBridge22 : (q11EdgeS002G027082F04LogY * q11EdgeS002G027082F04LogH0) = N3.frac (-566727644580613504185501649095072576686365899443563408239262806409330090903788655959755475981048809178414750431146779397335827149964) (3800098601601913011444342148663831812120542014448544336384265456142043346806895917052979913447046679673400706482562976419268243187935) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3800098601601913011444342148663831812120542014448544336384265456142043346806895917052979913447046679673400706482562976419268243187935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3800098601601913011444342148663831812120542014448544336384265456142043346806895917052979913447046679673400706482562976419268243187935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-566727644580613504185501649095072576686365899443563408239262806409330090903788655959755475981048809178414750431146779397335827149964 : Int) * (3800098601601913011444342148663831812120542014448544336384265456142043346806895917052979913447046679673400706482562976419268243187935 : Int) = (-1133455289161227008371003298190145153372731798887126816478525612818660181807577311919510951962097618356829500862293558794671654299928 : Int) * 1 * 3800098601601913011444342148663831812120542014448544336384265456142043346806895917052979913447046679673400706482562976419268243187935 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G027082F04LogY * q11EdgeS002G027082F04LogH0)) = N3.frac (-1133455289161227008371003298190145153372731798887126816478525612818660181807577311919510951962097618356829500862293558794671654299928) (3800098601601913011444342148663831812120542014448544336384265456142043346806895917052979913447046679673400706482562976419268243187935) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (957730136097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (595549464691781377745369169476800098783882246163725421258173998869139175125625021330097757836098648587942949075877252837647137936977813205191041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (570375669871755275065442581694523616892350587808406803846129640910647386286299168750663053574681306931648377491711461739866272861644292849877059483815106977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (141781491679 : Int) * (65983370330243080197568408855233239356846990652234794264839747559021781309970441095533445152488114344413275900079624101439759033338241 : Int) * (570375669871755275065442581694523616892350587808406803846129640910647386286299168750663053574681306931648377491711461739866272861644292849877059483815106977 : Int) = (9355220671429734757078875036141521441477016916836018265814653590807907248179331813922334797953696470068831417164270459975729047305010899933996639 : Int) * 957730136097 * 595549464691781377745369169476800098783882246163725421258173998869139175125625021330097757836098648587942949075877252837647137936977813205191041 := rfl
  have hBridge32 : ((-q11EdgeS002G027082F04LogY) * q11EdgeS002G027082F04LogP6) = N3.frac (9355220671429734757078875036141521441477016916836018265814653590807907248179331813922334797953696470068831417164270459975729047305010899933996639) (570375669871755275065442581694523616892350587808406803846129640910647386286299168750663053574681306931648377491711461739866272861644292849877059483815106977) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (957730136097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (957730136097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (917247013588378142393409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-141781491679 : Int) * (-141781491679 : Int) * (917247013588378142393409 : Int) = (20101991382722346239041 : Int) * 957730136097 * 957730136097 := rfl
  have hBridge37 : (q11EdgeS002G027082F04LogY * q11EdgeS002G027082F04LogY) = N3.frac (20101991382722346239041) (917247013588378142393409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G027082F04LogY ^ 2) = (q11EdgeS002G027082F04LogY * q11EdgeS002G027082F04LogY) := pow_two q11EdgeS002G027082F04LogY
  have hBridge39 : (q11EdgeS002G027082F04LogY ^ 2) = N3.frac (20101991382722346239041) (917247013588378142393409) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (917247013588378142393409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (917247013588378142393409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 917247013588378142393409 - (20101991382722346239041 : Int) * 1) * (917247013588378142393409 : Int) = (897145022205655796154368 : Int) * 1 * 917247013588378142393409 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G027082F04LogY ^ 2)) = N3.frac (897145022205655796154368) (917247013588378142393409) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (570375669871755275065442581694523616892350587808406803846129640910647386286299168750663053574681306931648377491711461739866272861644292849877059483815106977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (917247013588378142393409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (557875561797463056099032046299231137699576539612175832450135991708739245797430693394475513195821569239926569000299746079319369581346886507166610030386479104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (897145022205655796154368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (9355220671429734757078875036141521441477016916836018265814653590807907248179331813922334797953696470068831417164270459975729047305010899933996639 : Int) * 917247013588378142393409 * (557875561797463056099032046299231137699576539612175832450135991708739245797430693394475513195821569239926569000299746079319369581346886507166610030386479104 : Int) = (9355220671429734757078875036141521441477016916836018265814653590807907248179331813922334797953696470068831417164270459975729047305010899933996639 : Int) * 570375669871755275065442581694523616892350587808406803846129640910647386286299168750663053574681306931648377491711461739866272861644292849877059483815106977 * (897145022205655796154368 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G027082F04LogY) * q11EdgeS002G027082F04LogP6) / ((1 : Rat) - (q11EdgeS002G027082F04LogY ^ 2))) = N3.frac (9355220671429734757078875036141521441477016916836018265814653590807907248179331813922334797953696470068831417164270459975729047305010899933996639) (557875561797463056099032046299231137699576539612175832450135991708739245797430693394475513195821569239926569000299746079319369581346886507166610030386479104) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (557875561797463056099032046299231137699576539612175832450135991708739245797430693394475513195821569239926569000299746079319369581346886507166610030386479104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (278937780898731528049516023149615568849788269806087916225067995854369622898715346697237756597910784619963284500149873039659684790673443253583305015193239552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (9355220671429734757078875036141521441477016916836018265814653590807907248179331813922334797953696470068831417164270459975729047305010899933996639 : Int) * (278937780898731528049516023149615568849788269806087916225067995854369622898715346697237756597910784619963284500149873039659684790673443253583305015193239552 : Int) = (9355220671429734757078875036141521441477016916836018265814653590807907248179331813922334797953696470068831417164270459975729047305010899933996639 : Int) * 1 * 557875561797463056099032046299231137699576539612175832450135991708739245797430693394475513195821569239926569000299746079319369581346886507166610030386479104 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G027082F04LogY) * q11EdgeS002G027082F04LogP6) / ((1 : Rat) - (q11EdgeS002G027082F04LogY ^ 2)))) = N3.frac (9355220671429734757078875036141521441477016916836018265814653590807907248179331813922334797953696470068831417164270459975729047305010899933996639) (278937780898731528049516023149615568849788269806087916225067995854369622898715346697237756597910784619963284500149873039659684790673443253583305015193239552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS002G027082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS002G027082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G027082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G027082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((815948644419 : Int) * 549755813888 - (407974322209 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G027082F04LogUp - q11EdgeS002G027082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (815948644418 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (407974322209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (815948644418 : Int) = (1 : Int) * 1099511627776 * (407974322209 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G027082F04LogUp - q11EdgeS002G027082F04LogDown) / q11EdgeS002G027082F04LogDown) = N3.frac (1) (815948644418) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3800098601601913011444342148663831812120542014448544336384265456142043346806895917052979913447046679673400706482562976419268243187935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (278937780898731528049516023149615568849788269806087916225067995854369622898715346697237756597910784619963284500149873039659684790673443253583305015193239552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (15341577949430234042723381273228856286738354839334835392378739771990329259429344068348076612885093154097980647508243017181282663487039378947081775835628175360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1133455289161227008371003298190145153372731798887126816478525612818660181807577311919510951962097618356829500862293558794671654299928 : Int) * 278937780898731528049516023149615568849788269806087916225067995854369622898715346697237756597910784619963284500149873039659684790673443253583305015193239552 - (9355220671429734757078875036141521441477016916836018265814653590807907248179331813922334797953696470068831417164270459975729047305010899933996639 : Int) * 3800098601601913011444342148663831812120542014448544336384265456142043346806895917052979913447046679673400706482562976419268243187935) * (15341577949430234042723381273228856286738354839334835392378739771990329259429344068348076612885093154097980647508243017181282663487039378947081775835628175360 : Int) = (-4575931968051038708342868057857403997576367617921769329452042998767730540152156984501448914656762295921370698404000716772714112546405840999317352307836599913 : Int) * 3800098601601913011444342148663831812120542014448544336384265456142043346806895917052979913447046679673400706482562976419268243187935 * 278937780898731528049516023149615568849788269806087916225067995854369622898715346697237756597910784619963284500149873039659684790673443253583305015193239552 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G027082F04LogY * q11EdgeS002G027082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G027082F04LogY) * q11EdgeS002G027082F04LogP6) / ((1 : Rat) - (q11EdgeS002G027082F04LogY ^ 2))))) = N3.frac (-4575931968051038708342868057857403997576367617921769329452042998767730540152156984501448914656762295921370698404000716772714112546405840999317352307836599913) (15341577949430234042723381273228856286738354839334835392378739771990329259429344068348076612885093154097980647508243017181282663487039378947081775835628175360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G027082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (15341577949430234042723381273228856286738354839334835392378739771990329259429344068348076612885093154097980647508243017181282663487039378947081775835628175360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1463086886351607708237016799281011227296672328885539569127916314314873624747213751635368024147519412431524338484596540182235971783355653662403276046336000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4575931968051038708342868057857403997576367617921769329452042998767730540152156984501448914656762295921370698404000716772714112546405840999317352307836599913 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 15341577949430234042723381273228856286738354839334835392378739771990329259429344068348076612885093154097980647508243017181282663487039378947081775835628175360) * (1463086886351607708237016799281011227296672328885539569127916314314873624747213751635368024147519412431524338484596540182235971783355653662403276046336000000000000000000000 : Int) = (5648412421977818008748228084488655712829873735733833187474666704959827805728470439860054553643976758693041092883591531670947888108138450672200983035472259864795000372611047 : Int) * 15341577949430234042723381273228856286738354839334835392378739771990329259429344068348076612885093154097980647508243017181282663487039378947081775835628175360 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G027082F04LogY * q11EdgeS002G027082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G027082F04LogY) * q11EdgeS002G027082F04LogP6) / ((1 : Rat) - (q11EdgeS002G027082F04LogY ^ 2))))) + ((q11EdgeS002G027082F04LogK : Rat) * L2.lo)) = N3.frac (5648412421977818008748228084488655712829873735733833187474666704959827805728470439860054553643976758693041092883591531670947888108138450672200983035472259864795000372611047) (1463086886351607708237016799281011227296672328885539569127916314314873624747213751635368024147519412431524338484596540182235971783355653662403276046336000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3800098601601913011444342148663831812120542014448544336384265456142043346806895917052979913447046679673400706482562976419268243187935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (278937780898731528049516023149615568849788269806087916225067995854369622898715346697237756597910784619963284500149873039659684790673443253583305015193239552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (15341577949430234042723381273228856286738354839334835392378739771990329259429344068348076612885093154097980647508243017181282663487039378947081775835628175360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1133455289161227008371003298190145153372731798887126816478525612818660181807577311919510951962097618356829500862293558794671654299928 : Int) * 278937780898731528049516023149615568849788269806087916225067995854369622898715346697237756597910784619963284500149873039659684790673443253583305015193239552 + (9355220671429734757078875036141521441477016916836018265814653590807907248179331813922334797953696470068831417164270459975729047305010899933996639 : Int) * 3800098601601913011444342148663831812120542014448544336384265456142043346806895917052979913447046679673400706482562976419268243187935) * (15341577949430234042723381273228856286738354839334835392378739771990329259429344068348076612885093154097980647508243017181282663487039378947081775835628175360 : Int) = (-4575931967021964434485597234578727743600800259359297468600080989528118645163287187201722415125305468146464086696429260884644361949075645795766153315096969623 : Int) * 3800098601601913011444342148663831812120542014448544336384265456142043346806895917052979913447046679673400706482562976419268243187935 * 278937780898731528049516023149615568849788269806087916225067995854369622898715346697237756597910784619963284500149873039659684790673443253583305015193239552 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G027082F04LogY * q11EdgeS002G027082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G027082F04LogY) * q11EdgeS002G027082F04LogP6) / ((1 : Rat) - (q11EdgeS002G027082F04LogY ^ 2))))) = N3.frac (-4575931967021964434485597234578727743600800259359297468600080989528118645163287187201722415125305468146464086696429260884644361949075645795766153315096969623) (15341577949430234042723381273228856286738354839334835392378739771990329259429344068348076612885093154097980647508243017181282663487039378947081775835628175360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (15341577949430234042723381273228856286738354839334835392378739771990329259429344068348076612885093154097980647508243017181282663487039378947081775835628175360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (815948644418 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (15341577949430234042723381273228856286738354839334835392378739771990329259429344068348076612885093154097980647508243017181282663487039378947081775835628175360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4575931967021964434485597234578727743600800259359297468600080989528118645163287187201722415125305468146464086696429260884644361949075645795766153315096969623 : Int) * 815948644418 + (1 : Int) * 15341577949430234042723381273228856286738354839334835392378739771990329259429344068348076612885093154097980647508243017181282663487039378947081775835628175360) * (15341577949430234042723381273228856286738354839334835392378739771990329259429344068348076612885093154097980647508243017181282663487039378947081775835628175360 : Int) = (-4575931967003162297789392441445068491213637411413067798295229262603806582800661473723789610527652182149868914209665255001890681488041330711133577256093598103 : Int) * 15341577949430234042723381273228856286738354839334835392378739771990329259429344068348076612885093154097980647508243017181282663487039378947081775835628175360 * 815948644418 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G027082F04LogY * q11EdgeS002G027082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G027082F04LogY) * q11EdgeS002G027082F04LogP6) / ((1 : Rat) - (q11EdgeS002G027082F04LogY ^ 2))))) + ((q11EdgeS002G027082F04LogUp - q11EdgeS002G027082F04LogDown) / q11EdgeS002G027082F04LogDown)) = N3.frac (-4575931967003162297789392441445068491213637411413067798295229262603806582800661473723789610527652182149868914209665255001890681488041330711133577256093598103) (15341577949430234042723381273228856286738354839334835392378739771990329259429344068348076612885093154097980647508243017181282663487039378947081775835628175360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G027082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (15341577949430234042723381273228856286738354839334835392378739771990329259429344068348076612885093154097980647508243017181282663487039378947081775835628175360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1463086886351607708237016799281011227296672328885539569127916314314873624747213751635368024147519412431524338484596540182235971783355653662403276046336000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4575931967003162297789392441445068491213637411413067798295229262603806582800661473723789610527652182149868914209665255001890681488041330711133577256093598103 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 15341577949430234042723381273228856286738354839334835392378739771990329259429344068348076612885093154097980647508243017181282663487039378947081775835628175360) * (1463086886351607708237016799281011227296672328885539569127916314314873624747213751635368024147519412431524338484596540182235971783355653662403276046336000000000000000000000 : Int) = (5648412422077751290708288688975971549795346004233977637555275441493940065565217413795143787012438956777070313833875156386315330710621624842816319552106746834140330673420313 : Int) * 15341577949430234042723381273228856286738354839334835392378739771990329259429344068348076612885093154097980647508243017181282663487039378947081775835628175360 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G027082F04LogY * q11EdgeS002G027082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G027082F04LogY) * q11EdgeS002G027082F04LogP6) / ((1 : Rat) - (q11EdgeS002G027082F04LogY ^ 2))))) + ((q11EdgeS002G027082F04LogUp - q11EdgeS002G027082F04LogDown) / q11EdgeS002G027082F04LogDown)) + ((q11EdgeS002G027082F04LogK : Rat) * L2.hi)) = N3.frac (5648412422077751290708288688975971549795346004233977637555275441493940065565217413795143787012438956777070313833875156386315330710621624842816319552106746834140330673420313) (1463086886351607708237016799281011227296672328885539569127916314314873624747213751635368024147519412431524338484596540182235971783355653662403276046336000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1463086886351607708237016799281011227296672328885539569127916314314873624747213751635368024147519412431524338484596540182235971783355653662403276046336000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4244789010395 : Int) * 1463086886351607708237016799281011227296672328885539569127916314314873624747213751635368024147519412431524338484596540182235971783355653662403276046336000000000000000000000 ≤ (5648412421977818008748228084488655712829873735733833187474666704959827805728470439860054553643976758693041092883591531670947888108138450672200983035472259864795000372611047 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 666560298790839804806304388089932530627504972218778524442417344964787959398147814474608139235912902708172917618686038007432569805224703826868387171304536236098814289641472 rfl
  have hInt115 : (5648412421977818008748228084488655712829873735733833187474666704959827805728470439860054553643976758693041092883591531670947888108138450672200983035472259864795000372611047 : Int) * 1099511627776 < ((4244789010395 : Int)+1) * 1463086886351607708237016799281011227296672328885539569127916314314873624747213751635368024147519412431524338484596540182235971783355653662403276046336000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 796526587560767903430712411191078696669167356666761044685498969350085665349065937160759884911606509723351420865910502174803401978130949835534888875031463763901185710358527 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G027082F04LogY * q11EdgeS002G027082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G027082F04LogY) * q11EdgeS002G027082F04LogP6) / ((1 : Rat) - (q11EdgeS002G027082F04LogY ^ 2))))) + ((q11EdgeS002G027082F04LogK : Rat) * L2.lo))) = N3.frac (4244789010395) 1099511627776 := root129_rdn_cert (4244789010395 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1463086886351607708237016799281011227296672328885539569127916314314873624747213751635368024147519412431524338484596540182235971783355653662403276046336000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4244789010471 : Int)-1) * 1463086886351607708237016799281011227296672328885539569127916314314873624747213751635368024147519412431524338484596540182235971783355653662403276046336000000000000000000000 < (5648412422077751290708288688975971549795346004233977637555275441493940065565217413795143787012438956777070313833875156386315330710621624842816319552106746834140330673420313 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 812849339324472746489210288944336730558234705065797159437185135568799435369323586591813325465874126139357310945107022150259218038138080101421152579649668343270604053413887 rfl
  have hInt119 : (5648412422077751290708288688975971549795346004233977637555275441493940065565217413795143787012438956777070313833875156386315330710621624842816319552106746834140330673420313 : Int) * 1099511627776 ≤ (4244789010471 : Int) * 1463086886351607708237016799281011227296672328885539569127916314314873624747213751635368024147519412431524338484596540182235971783355653662403276046336000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 650237547027134961747806510336674496738437623819742409690731178746074189377890165043554698681645286292167027539489518031976753745217573560982123466686331656729395946586112 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G027082F04LogY * q11EdgeS002G027082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G027082F04LogY) * q11EdgeS002G027082F04LogP6) / ((1 : Rat) - (q11EdgeS002G027082F04LogY ^ 2))))) + ((q11EdgeS002G027082F04LogUp - q11EdgeS002G027082F04LogDown) / q11EdgeS002G027082F04LogDown)) + ((q11EdgeS002G027082F04LogK : Rat) * L2.hi))) = N3.frac (4244789010471) 1099511627776 := root129_rup_cert (4244789010471 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G027082F04LogPositive.lo = N3.frac (4244789010395) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G027082F04LogPositive.hi = N3.frac (4244789010471) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4244789010395 : Int) * 1099511627776 = (4244789010395 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G027082F04LogY * q11EdgeS002G027082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G027082F04LogY) * q11EdgeS002G027082F04LogP6) / ((1 : Rat) - (q11EdgeS002G027082F04LogY ^ 2))))) + ((q11EdgeS002G027082F04LogK : Rat) * L2.lo))) = q11EdgeS002G027082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4244789010471 : Int) * 1099511627776 = (4244789010471 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G027082F04LogY * q11EdgeS002G027082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G027082F04LogY) * q11EdgeS002G027082F04LogP6) / ((1 : Rat) - (q11EdgeS002G027082F04LogY ^ 2))))) + ((q11EdgeS002G027082F04LogUp - q11EdgeS002G027082F04LogDown) / q11EdgeS002G027082F04LogDown)) + ((q11EdgeS002G027082F04LogK : Rat) * L2.hi))) = q11EdgeS002G027082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G027082F04LogValue : QI := ⟨((4244789010395 : Rat) / 1099511627776), ((4244789010471 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G027082F04LogValue_exact : logI q11EdgeS002G027082F04LogArgument = q11EdgeS002G027082F04LogValue := by
  refine q11LogI082_exact q11EdgeS002G027082F04LogArgument q11EdgeS002G027082F04LogK q11EdgeS002G027082F04LogPositive q11EdgeS002G027082F04LogValue q11EdgeS002G027082F04LogK_exact q11EdgeS002G027082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082F04LogArgument = N3.frac (1203634324369443837222040594739414675981586121) (25342624660862329788976982382332178025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25342624660862329788976982382332178025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25342624660862329788976982382332178024999999 rfl
  have hInt7 : (0 : Int) * 25342624660862329788976982382332178025000000 < (1203634324369443837222040594739414675981586121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1203634324369443837222040594739414675981586120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G027082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G027082F04LogPositive.lo = N3.frac (4244789010395) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G027082F04LogPositive.hi = N3.frac (4244789010471) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G027082F04LogValue.lo = N3.frac (4244789010395) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G027082F04LogValue.hi = N3.frac (4244789010471) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4244789010395 : Int) * 1099511627776 = (4244789010395 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G027082F04LogPositive.lo = q11EdgeS002G027082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4244789010471 : Int) * 1099511627776 = (4244789010471 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G027082F04LogPositive.hi = q11EdgeS002G027082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G027082F04AtanMagnitude : Rat := ((34680527714149890336989 : Rat) / 946214477550000000000)
def q11EdgeS002G027082F04AtanReduced : Rat := ((946214477550000000000 : Rat) / 34680527714149890336989)
def q11EdgeS002G027082F04AtanRatio : Rat := ((946214477550000000000 : Rat) / 34680527714149890336989)
def q11EdgeS002G027082F04AtanDown : Rat := ((7499697157 : Rat) / 274877906944)
def q11EdgeS002G027082F04AtanUp : Rat := ((29998788629 : Rat) / 1099511627776)
def q11EdgeS002G027082F04AtanIndex : Nat := 0
theorem q11EdgeS002G027082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G027082F04AtanArgument = q11EdgeS002G027082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G027082F04AtanArgument = N3.frac (34680527714149890336989) (946214477550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (946214477550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 946214477549999999999 rfl
  have hInt5 : (0 : Int) * 946214477550000000000 ≤ (34680527714149890336989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34680527714149890336989 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G027082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G027082F04AtanMagnitude = N3.frac (34680527714149890336989) (946214477550000000000) := rfl
  have hInt8 : (946214477550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (946214477550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34680527714149890336989 : Int) * 946214477550000000000 = (34680527714149890336989 : Int) * 946214477550000000000 := rfl
  have hBridge11 : q11EdgeS002G027082F04AtanArgument = q11EdgeS002G027082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G027082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G027082F04AtanMagnitude = q11EdgeS002G027082F04AtanReduced := by
  have hBridge1 : q11EdgeS002G027082F04AtanMagnitude = N3.frac (34680527714149890336989) (946214477550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (946214477550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 946214477549999999999 rfl
  have hInt5 : (1 : Int) * 946214477550000000000 < (34680527714149890336989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33734313236599890336988 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G027082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (946214477550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34680527714149890336989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34680527714149890336989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 946214477550000000000 * (34680527714149890336989 : Int) = (946214477550000000000 : Int) * 1 * (34680527714149890336989 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G027082F04AtanMagnitude) = N3.frac (946214477550000000000) (34680527714149890336989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G027082F04AtanReduced = N3.frac (946214477550000000000) (34680527714149890336989) := rfl
  have hInt14 : (34680527714149890336989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34680527714149890336989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (946214477550000000000 : Int) * 34680527714149890336989 = (946214477550000000000 : Int) * 34680527714149890336989 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G027082F04AtanMagnitude) = q11EdgeS002G027082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G027082F04AtanIndex_exact : atIdx q11EdgeS002G027082F04AtanReduced = q11EdgeS002G027082F04AtanIndex := by
  have hBridge1 : q11EdgeS002G027082F04AtanReduced = N3.frac (946214477550000000000) (34680527714149890336989) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (34680527714149890336989 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34680527714149890336988 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (946214477550000000000 : Int) * 8 < (1 : Int) * 34680527714149890336989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27110811893749890336988 rfl
  have hBridge13 : q11EdgeS002G027082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G027082F04AtanIndex]
theorem q11EdgeS002G027082F04AtanRatio_exact : (q11EdgeS002G027082F04AtanReduced - (q11EdgeS002G027082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G027082F04AtanReduced * ((q11EdgeS002G027082F04AtanIndex : Rat) / 4)) = q11EdgeS002G027082F04AtanRatio := by
  have hBridge1 : q11EdgeS002G027082F04AtanReduced = N3.frac (946214477550000000000) (34680527714149890336989) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G027082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G027082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G027082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G027082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34680527714149890336989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34680527714149890336989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((946214477550000000000 : Int) * 1 - (0 : Int) * 34680527714149890336989) * (34680527714149890336989 : Int) = (946214477550000000000 : Int) * 34680527714149890336989 * 1 := rfl
  have hBridge16 : (q11EdgeS002G027082F04AtanReduced - ((q11EdgeS002G027082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (946214477550000000000) (34680527714149890336989) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34680527714149890336989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (946214477550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 34680527714149890336989 * 1 := rfl
  have hBridge22 : (q11EdgeS002G027082F04AtanReduced * ((q11EdgeS002G027082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G027082F04AtanReduced * ((q11EdgeS002G027082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34680527714149890336989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34680527714149890336989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (946214477550000000000 : Int) * 1 * (34680527714149890336989 : Int) = (946214477550000000000 : Int) * 34680527714149890336989 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G027082F04AtanReduced - ((q11EdgeS002G027082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G027082F04AtanReduced * ((q11EdgeS002G027082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (946214477550000000000) (34680527714149890336989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G027082F04AtanRatio = N3.frac (946214477550000000000) (34680527714149890336989) := rfl
  have hInt35 : (34680527714149890336989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34680527714149890336989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (946214477550000000000 : Int) * 34680527714149890336989 = (946214477550000000000 : Int) * 34680527714149890336989 := rfl
  have hBridge38 : ((q11EdgeS002G027082F04AtanReduced - ((q11EdgeS002G027082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G027082F04AtanReduced * ((q11EdgeS002G027082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G027082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G027082F04AtanDown_exact : rdn q11EdgeS002G027082F04AtanRatio = q11EdgeS002G027082F04AtanDown := by
  have hBridge1 : q11EdgeS002G027082F04AtanRatio = N3.frac (946214477550000000000) (34680527714149890336989) := rfl
  have hInt2 : 0 < (34680527714149890336989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (29998788628 : Int) * 34680527714149890336989 ≤ (946214477550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31939343500087299038908 rfl
  have hInt4 : (946214477550000000000 : Int) * 1099511627776 < ((29998788628 : Int)+1) * 34680527714149890336989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2741184214062591298080 rfl
  have hBridge5 : (rdn q11EdgeS002G027082F04AtanRatio) = N3.frac (29998788628) 1099511627776 := root129_rdn_cert (29998788628 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G027082F04AtanDown = N3.frac (7499697157) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29998788628 : Int) * 274877906944 = (7499697157 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G027082F04AtanRatio) = q11EdgeS002G027082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G027082F04AtanUp_exact : rup q11EdgeS002G027082F04AtanRatio = q11EdgeS002G027082F04AtanUp := by
  have hBridge1 : q11EdgeS002G027082F04AtanRatio = N3.frac (946214477550000000000) (34680527714149890336989) := rfl
  have hInt2 : 0 < (34680527714149890336989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((29998788629 : Int)-1) * 34680527714149890336989 < (946214477550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31939343500087299038907 rfl
  have hInt4 : (946214477550000000000 : Int) * 1099511627776 ≤ (29998788629 : Int) * 34680527714149890336989 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2741184214062591298081 rfl
  have hBridge5 : (rup q11EdgeS002G027082F04AtanRatio) = N3.frac (29998788629) 1099511627776 := root129_rup_cert (29998788629 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G027082F04AtanUp = N3.frac (29998788629) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29998788629 : Int) * 1099511627776 = (29998788629 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G027082F04AtanRatio) = q11EdgeS002G027082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G027082F04AtanH0 : Rat := ((8530880584194959569290252746460163525973971802897559594973417070722870459610095523007304361752956910223735649820905373 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS002G027082F04AtanH1 : Rat := ((37627620216705765179936863011634388462712640652712715720140824535865638220352044139313186155483 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS002G027082F04AtanH2 : Rat := ((298773033741580806615031403032996112460489283200916570206098536474537453 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS002G027082F04AtanH3 : Rat := ((564863052046413606394458903717313543044830079439 : Rat) / (693 * 2 ^ 152))
def q11EdgeS002G027082F04AtanH4 : Rat := ((830630291868037132666655 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G027082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G027082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G027082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G027082F04AtanP1 : Rat := ((56245457446713882649 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G027082F04AtanP2 : Rat := ((3163551483390102155228044137344543257201 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G027082F04AtanP3 : Rat := ((177935400339506571102682248579777092561061520934791738205449 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G027082F04AtanP4 : Rat := ((10008057988059715792538530159285136050430196690992875644923852217156674438354401 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G027082F04AtanP5 : Rat := ((562907799691657699663941742669624261849469002846656304979091364296004306261406741708402872986688249 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G027082F04AtanP6 : Rat := ((31661006693980475178833125769784774997702137757191428636084640794048019588415359817126787464434170262124699602933291601 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G027082F04AtanH6_exact : hsum (-q11EdgeS002G027082F04AtanDown ^ 2) 6 0 = q11EdgeS002G027082F04AtanH6 := by
  have hBridge1 : q11EdgeS002G027082F04AtanDown = N3.frac (7499697157) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7499697157 : Int) * (7499697157 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (56245457446713882649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G027082F04AtanDown * q11EdgeS002G027082F04AtanDown) = N3.frac (56245457446713882649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F04AtanDown ^ 2) = (q11EdgeS002G027082F04AtanDown * q11EdgeS002G027082F04AtanDown) := pow_two q11EdgeS002G027082F04AtanDown
  have hBridge8 : (q11EdgeS002G027082F04AtanDown ^ 2) = N3.frac (56245457446713882649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082F04AtanDown ^ 2)) = N3.frac (-56245457446713882649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (56245457446713882649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G027082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G027082F04AtanH5_exact : hsum (-q11EdgeS002G027082F04AtanDown ^ 2) 5 1 = q11EdgeS002G027082F04AtanH5 := by
  have hBridge1 : q11EdgeS002G027082F04AtanDown = N3.frac (7499697157) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7499697157 : Int) * (7499697157 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (56245457446713882649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G027082F04AtanDown * q11EdgeS002G027082F04AtanDown) = N3.frac (56245457446713882649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F04AtanDown ^ 2) = (q11EdgeS002G027082F04AtanDown * q11EdgeS002G027082F04AtanDown) := pow_two q11EdgeS002G027082F04AtanDown
  have hBridge8 : (q11EdgeS002G027082F04AtanDown ^ 2) = N3.frac (56245457446713882649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082F04AtanDown ^ 2)) = N3.frac (-56245457446713882649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (56245457446713882649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-56245457446713882649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G027082F04AtanDown ^ 2)) * q11EdgeS002G027082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G027082F04AtanDown ^ 2)) * q11EdgeS002G027082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G027082F04AtanDown ^ 2)) * q11EdgeS002G027082F04AtanH6)) = q11EdgeS002G027082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082F04AtanDown ^ 2) 5 0 q11EdgeS002G027082F04AtanH6 q11EdgeS002G027082F04AtanH5 q11EdgeS002G027082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3a633965cc488b40 : q11EdgeS002G027082F04AtanH4 = N3.frac (830630291868037132666655) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G027082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F04AtanH4_exact : hsum (-q11EdgeS002G027082F04AtanDown ^ 2) 4 2 = q11EdgeS002G027082F04AtanH4 := by
  have hBridge1 : q11EdgeS002G027082F04AtanDown = N3.frac (7499697157) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7499697157 : Int) * (7499697157 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (56245457446713882649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G027082F04AtanDown * q11EdgeS002G027082F04AtanDown) = N3.frac (56245457446713882649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F04AtanDown ^ 2) = (q11EdgeS002G027082F04AtanDown * q11EdgeS002G027082F04AtanDown) := pow_two q11EdgeS002G027082F04AtanDown
  have hBridge8 : (q11EdgeS002G027082F04AtanDown ^ 2) = N3.frac (56245457446713882649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082F04AtanDown ^ 2)) = N3.frac (-56245457446713882649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (56245457446713882649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082F04AtanH4 = N3.frac (830630291868037132666655) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3a633965cc488b40
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-56245457446713882649 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-56245457446713882649 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G027082F04AtanDown ^ 2)) * q11EdgeS002G027082F04AtanH5) = N3.frac (-56245457446713882649) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-56245457446713882649 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830630291868037132666655 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G027082F04AtanDown ^ 2)) * q11EdgeS002G027082F04AtanH5)) = N3.frac (830630291868037132666655) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830630291868037132666655 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830630291868037132666655 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G027082F04AtanDown ^ 2)) * q11EdgeS002G027082F04AtanH5)) = q11EdgeS002G027082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082F04AtanDown ^ 2) 4 1 q11EdgeS002G027082F04AtanH5 q11EdgeS002G027082F04AtanH4 q11EdgeS002G027082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d47f8845df4c4976 : q11EdgeS002G027082F04AtanH3 = N3.frac (564863052046413606394458903717313543044830079439) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G027082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F04AtanH3_exact : hsum (-q11EdgeS002G027082F04AtanDown ^ 2) 3 3 = q11EdgeS002G027082F04AtanH3 := by
  have hBridge1 : q11EdgeS002G027082F04AtanDown = N3.frac (7499697157) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7499697157 : Int) * (7499697157 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (56245457446713882649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G027082F04AtanDown * q11EdgeS002G027082F04AtanDown) = N3.frac (56245457446713882649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F04AtanDown ^ 2) = (q11EdgeS002G027082F04AtanDown * q11EdgeS002G027082F04AtanDown) := pow_two q11EdgeS002G027082F04AtanDown
  have hBridge8 : (q11EdgeS002G027082F04AtanDown ^ 2) = N3.frac (56245457446713882649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082F04AtanDown ^ 2)) = N3.frac (-56245457446713882649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (56245457446713882649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082F04AtanH3 = N3.frac (564863052046413606394458903717313543044830079439) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d47f8845df4c4976
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082F04AtanH4 = N3.frac (830630291868037132666655) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3a633965cc488b40
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-56245457446713882649 : Int) * (830630291868037132666655 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-46719180735215214946048597812361566105369095 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082F04AtanDown ^ 2)) * q11EdgeS002G027082F04AtanH4) = N3.frac (-46719180735215214946048597812361566105369095) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-46719180735215214946048597812361566105369095 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564863052046413606394458903717313543044830079439 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G027082F04AtanDown ^ 2)) * q11EdgeS002G027082F04AtanH4)) = N3.frac (564863052046413606394458903717313543044830079439) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564863052046413606394458903717313543044830079439 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564863052046413606394458903717313543044830079439 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G027082F04AtanDown ^ 2)) * q11EdgeS002G027082F04AtanH4)) = q11EdgeS002G027082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082F04AtanDown ^ 2) 3 2 q11EdgeS002G027082F04AtanH4 q11EdgeS002G027082F04AtanH3 q11EdgeS002G027082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fdc4b5696351e84f : q11EdgeS002G027082F04AtanH2 = N3.frac (298773033741580806615031403032996112460489283200916570206098536474537453) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G027082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F04AtanH2_exact : hsum (-q11EdgeS002G027082F04AtanDown ^ 2) 2 4 = q11EdgeS002G027082F04AtanH2 := by
  have hBridge1 : q11EdgeS002G027082F04AtanDown = N3.frac (7499697157) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7499697157 : Int) * (7499697157 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (56245457446713882649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G027082F04AtanDown * q11EdgeS002G027082F04AtanDown) = N3.frac (56245457446713882649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F04AtanDown ^ 2) = (q11EdgeS002G027082F04AtanDown * q11EdgeS002G027082F04AtanDown) := pow_two q11EdgeS002G027082F04AtanDown
  have hBridge8 : (q11EdgeS002G027082F04AtanDown ^ 2) = N3.frac (56245457446713882649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082F04AtanDown ^ 2)) = N3.frac (-56245457446713882649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (56245457446713882649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082F04AtanH2 = N3.frac (298773033741580806615031403032996112460489283200916570206098536474537453) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fdc4b5696351e84f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082F04AtanH3 = N3.frac (564863052046413606394458903717313543044830079439) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d47f8845df4c4976
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-56245457446713882649 : Int) * (564863052046413606394458903717313543044830079439 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-31770980757097485647292050375510489759874831242659492875658793753911 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082F04AtanDown ^ 2)) * q11EdgeS002G027082F04AtanH3) = N3.frac (-31770980757097485647292050375510489759874831242659492875658793753911) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-31770980757097485647292050375510489759874831242659492875658793753911 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298773033741580806615031403032996112460489283200916570206098536474537453 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G027082F04AtanDown ^ 2)) * q11EdgeS002G027082F04AtanH3)) = N3.frac (298773033741580806615031403032996112460489283200916570206098536474537453) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298773033741580806615031403032996112460489283200916570206098536474537453 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298773033741580806615031403032996112460489283200916570206098536474537453 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G027082F04AtanDown ^ 2)) * q11EdgeS002G027082F04AtanH3)) = q11EdgeS002G027082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082F04AtanDown ^ 2) 2 3 q11EdgeS002G027082F04AtanH3 q11EdgeS002G027082F04AtanH2 q11EdgeS002G027082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c2b55779ee24649e : q11EdgeS002G027082F04AtanH1 = N3.frac (37627620216705765179936863011634388462712640652712715720140824535865638220352044139313186155483) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G027082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F04AtanH1_exact : hsum (-q11EdgeS002G027082F04AtanDown ^ 2) 1 5 = q11EdgeS002G027082F04AtanH1 := by
  have hBridge1 : q11EdgeS002G027082F04AtanDown = N3.frac (7499697157) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7499697157 : Int) * (7499697157 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (56245457446713882649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G027082F04AtanDown * q11EdgeS002G027082F04AtanDown) = N3.frac (56245457446713882649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F04AtanDown ^ 2) = (q11EdgeS002G027082F04AtanDown * q11EdgeS002G027082F04AtanDown) := pow_two q11EdgeS002G027082F04AtanDown
  have hBridge8 : (q11EdgeS002G027082F04AtanDown ^ 2) = N3.frac (56245457446713882649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082F04AtanDown ^ 2)) = N3.frac (-56245457446713882649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (56245457446713882649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082F04AtanH1 = N3.frac (37627620216705765179936863011634388462712640652712715720140824535865638220352044139313186155483) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c2b55779ee24649e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082F04AtanH2 = N3.frac (298773033741580806615031403032996112460489283200916570206098536474537453) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fdc4b5696351e84f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-56245457446713882649 : Int) * (298773033741580806615031403032996112460489283200916570206098536474537453 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-16804625955537694304013310170919953518495262233786191615050968203328199274418190955997352997 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082F04AtanDown ^ 2)) * q11EdgeS002G027082F04AtanH2) = N3.frac (-16804625955537694304013310170919953518495262233786191615050968203328199274418190955997352997) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-16804625955537694304013310170919953518495262233786191615050968203328199274418190955997352997 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37627620216705765179936863011634388462712640652712715720140824535865638220352044139313186155483 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G027082F04AtanDown ^ 2)) * q11EdgeS002G027082F04AtanH2)) = N3.frac (37627620216705765179936863011634388462712640652712715720140824535865638220352044139313186155483) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37627620216705765179936863011634388462712640652712715720140824535865638220352044139313186155483 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37627620216705765179936863011634388462712640652712715720140824535865638220352044139313186155483 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G027082F04AtanDown ^ 2)) * q11EdgeS002G027082F04AtanH2)) = q11EdgeS002G027082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082F04AtanDown ^ 2) 1 4 q11EdgeS002G027082F04AtanH2 q11EdgeS002G027082F04AtanH1 q11EdgeS002G027082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_86a075ed61b874a8 : q11EdgeS002G027082F04AtanH0 = N3.frac (8530880584194959569290252746460163525973971802897559594973417070722870459610095523007304361752956910223735649820905373) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G027082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F04AtanH0_exact : hsum (-q11EdgeS002G027082F04AtanDown ^ 2) 0 6 = q11EdgeS002G027082F04AtanH0 := by
  have hBridge1 : q11EdgeS002G027082F04AtanDown = N3.frac (7499697157) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7499697157 : Int) * (7499697157 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (56245457446713882649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G027082F04AtanDown * q11EdgeS002G027082F04AtanDown) = N3.frac (56245457446713882649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F04AtanDown ^ 2) = (q11EdgeS002G027082F04AtanDown * q11EdgeS002G027082F04AtanDown) := pow_two q11EdgeS002G027082F04AtanDown
  have hBridge8 : (q11EdgeS002G027082F04AtanDown ^ 2) = N3.frac (56245457446713882649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082F04AtanDown ^ 2)) = N3.frac (-56245457446713882649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (56245457446713882649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082F04AtanH0 = N3.frac (8530880584194959569290252746460163525973971802897559594973417070722870459610095523007304361752956910223735649820905373) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_86a075ed61b874a8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082F04AtanH1 = N3.frac (37627620216705765179936863011634388462712640652712715720140824535865638220352044139313186155483) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c2b55779ee24649e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-56245457446713882649 : Int) * (37627620216705765179936863011634388462712640652712715720140824535865638220352044139313186155483 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-2116382711719835118926875227187838688609232862613699054135219634093661529769150027097674070557633238449724329914467 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082F04AtanDown ^ 2)) * q11EdgeS002G027082F04AtanH1) = N3.frac (-2116382711719835118926875227187838688609232862613699054135219634093661529769150027097674070557633238449724329914467) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-2116382711719835118926875227187838688609232862613699054135219634093661529769150027097674070557633238449724329914467 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8530880584194959569290252746460163525973971802897559594973417070722870459610095523007304361752956910223735649820905373 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G027082F04AtanDown ^ 2)) * q11EdgeS002G027082F04AtanH1)) = N3.frac (8530880584194959569290252746460163525973971802897559594973417070722870459610095523007304361752956910223735649820905373) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8530880584194959569290252746460163525973971802897559594973417070722870459610095523007304361752956910223735649820905373 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8530880584194959569290252746460163525973971802897559594973417070722870459610095523007304361752956910223735649820905373 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G027082F04AtanDown ^ 2)) * q11EdgeS002G027082F04AtanH1)) = q11EdgeS002G027082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082F04AtanDown ^ 2) 0 5 q11EdgeS002G027082F04AtanH1 q11EdgeS002G027082F04AtanH0 q11EdgeS002G027082F04AtanH1_exact hBridge33
theorem q11EdgeS002G027082F04AtanP0_exact : (q11EdgeS002G027082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G027082F04AtanP0 := by
  have hBridge1 : q11EdgeS002G027082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G027082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1857d2060fe375c7 : q11EdgeS002G027082F04AtanP1 = N3.frac (56245457446713882649) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G027082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F04AtanP1_exact : (q11EdgeS002G027082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G027082F04AtanP1 := by
  have hBridge1 : q11EdgeS002G027082F04AtanP1 = N3.frac (56245457446713882649) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_1857d2060fe375c7
  have hBridge2 : q11EdgeS002G027082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G027082F04AtanDown = N3.frac (7499697157) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7499697157 : Int) * (7499697157 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (56245457446713882649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G027082F04AtanDown * q11EdgeS002G027082F04AtanDown) = N3.frac (56245457446713882649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082F04AtanDown ^ 2) = (q11EdgeS002G027082F04AtanDown * q11EdgeS002G027082F04AtanDown) := pow_two q11EdgeS002G027082F04AtanDown
  have hBridge10 : (q11EdgeS002G027082F04AtanDown ^ 2) = N3.frac (56245457446713882649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (56245457446713882649 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (56245457446713882649 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082F04AtanP0 * (q11EdgeS002G027082F04AtanDown ^ 2)) = N3.frac (56245457446713882649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56245457446713882649 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (56245457446713882649 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082F04AtanP0 * (q11EdgeS002G027082F04AtanDown ^ 2)) = q11EdgeS002G027082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082F04AtanDown ^ 2) 0 q11EdgeS002G027082F04AtanP0 q11EdgeS002G027082F04AtanP1 q11EdgeS002G027082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d3bd2bd96dfce241 : q11EdgeS002G027082F04AtanP2 = N3.frac (3163551483390102155228044137344543257201) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G027082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F04AtanP2_exact : (q11EdgeS002G027082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G027082F04AtanP2 := by
  have hBridge1 : q11EdgeS002G027082F04AtanP2 = N3.frac (3163551483390102155228044137344543257201) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d3bd2bd96dfce241
  have hBridge2 : q11EdgeS002G027082F04AtanP1 = N3.frac (56245457446713882649) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_1857d2060fe375c7
  have hBridge3 : q11EdgeS002G027082F04AtanDown = N3.frac (7499697157) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7499697157 : Int) * (7499697157 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (56245457446713882649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G027082F04AtanDown * q11EdgeS002G027082F04AtanDown) = N3.frac (56245457446713882649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082F04AtanDown ^ 2) = (q11EdgeS002G027082F04AtanDown * q11EdgeS002G027082F04AtanDown) := pow_two q11EdgeS002G027082F04AtanDown
  have hBridge10 : (q11EdgeS002G027082F04AtanDown ^ 2) = N3.frac (56245457446713882649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (56245457446713882649 : Int) * (56245457446713882649 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (3163551483390102155228044137344543257201 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082F04AtanP1 * (q11EdgeS002G027082F04AtanDown ^ 2)) = N3.frac (3163551483390102155228044137344543257201) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3163551483390102155228044137344543257201 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (3163551483390102155228044137344543257201 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082F04AtanP1 * (q11EdgeS002G027082F04AtanDown ^ 2)) = q11EdgeS002G027082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082F04AtanDown ^ 2) 1 q11EdgeS002G027082F04AtanP1 q11EdgeS002G027082F04AtanP2 q11EdgeS002G027082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e28630c1517ced17 : q11EdgeS002G027082F04AtanP3 = N3.frac (177935400339506571102682248579777092561061520934791738205449) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G027082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F04AtanP3_exact : (q11EdgeS002G027082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G027082F04AtanP3 := by
  have hBridge1 : q11EdgeS002G027082F04AtanP3 = N3.frac (177935400339506571102682248579777092561061520934791738205449) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e28630c1517ced17
  have hBridge2 : q11EdgeS002G027082F04AtanP2 = N3.frac (3163551483390102155228044137344543257201) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d3bd2bd96dfce241
  have hBridge3 : q11EdgeS002G027082F04AtanDown = N3.frac (7499697157) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7499697157 : Int) * (7499697157 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (56245457446713882649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G027082F04AtanDown * q11EdgeS002G027082F04AtanDown) = N3.frac (56245457446713882649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082F04AtanDown ^ 2) = (q11EdgeS002G027082F04AtanDown * q11EdgeS002G027082F04AtanDown) := pow_two q11EdgeS002G027082F04AtanDown
  have hBridge10 : (q11EdgeS002G027082F04AtanDown ^ 2) = N3.frac (56245457446713882649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3163551483390102155228044137344543257201 : Int) * (56245457446713882649 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (177935400339506571102682248579777092561061520934791738205449 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082F04AtanP2 * (q11EdgeS002G027082F04AtanDown ^ 2)) = N3.frac (177935400339506571102682248579777092561061520934791738205449) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (177935400339506571102682248579777092561061520934791738205449 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (177935400339506571102682248579777092561061520934791738205449 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082F04AtanP2 * (q11EdgeS002G027082F04AtanDown ^ 2)) = q11EdgeS002G027082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082F04AtanDown ^ 2) 2 q11EdgeS002G027082F04AtanP2 q11EdgeS002G027082F04AtanP3 q11EdgeS002G027082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5cd3c1d8464f7749 : q11EdgeS002G027082F04AtanP4 = N3.frac (10008057988059715792538530159285136050430196690992875644923852217156674438354401) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G027082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F04AtanP4_exact : (q11EdgeS002G027082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G027082F04AtanP4 := by
  have hBridge1 : q11EdgeS002G027082F04AtanP4 = N3.frac (10008057988059715792538530159285136050430196690992875644923852217156674438354401) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_5cd3c1d8464f7749
  have hBridge2 : q11EdgeS002G027082F04AtanP3 = N3.frac (177935400339506571102682248579777092561061520934791738205449) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e28630c1517ced17
  have hBridge3 : q11EdgeS002G027082F04AtanDown = N3.frac (7499697157) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7499697157 : Int) * (7499697157 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (56245457446713882649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G027082F04AtanDown * q11EdgeS002G027082F04AtanDown) = N3.frac (56245457446713882649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082F04AtanDown ^ 2) = (q11EdgeS002G027082F04AtanDown * q11EdgeS002G027082F04AtanDown) := pow_two q11EdgeS002G027082F04AtanDown
  have hBridge10 : (q11EdgeS002G027082F04AtanDown ^ 2) = N3.frac (56245457446713882649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (177935400339506571102682248579777092561061520934791738205449 : Int) * (56245457446713882649 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (10008057988059715792538530159285136050430196690992875644923852217156674438354401 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082F04AtanP3 * (q11EdgeS002G027082F04AtanDown ^ 2)) = N3.frac (10008057988059715792538530159285136050430196690992875644923852217156674438354401) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10008057988059715792538530159285136050430196690992875644923852217156674438354401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (10008057988059715792538530159285136050430196690992875644923852217156674438354401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082F04AtanP3 * (q11EdgeS002G027082F04AtanDown ^ 2)) = q11EdgeS002G027082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082F04AtanDown ^ 2) 3 q11EdgeS002G027082F04AtanP3 q11EdgeS002G027082F04AtanP4 q11EdgeS002G027082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_43771fe8ae955e9e : q11EdgeS002G027082F04AtanP5 = N3.frac (562907799691657699663941742669624261849469002846656304979091364296004306261406741708402872986688249) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G027082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F04AtanP5_exact : (q11EdgeS002G027082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G027082F04AtanP5 := by
  have hBridge1 : q11EdgeS002G027082F04AtanP5 = N3.frac (562907799691657699663941742669624261849469002846656304979091364296004306261406741708402872986688249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_43771fe8ae955e9e
  have hBridge2 : q11EdgeS002G027082F04AtanP4 = N3.frac (10008057988059715792538530159285136050430196690992875644923852217156674438354401) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_5cd3c1d8464f7749
  have hBridge3 : q11EdgeS002G027082F04AtanDown = N3.frac (7499697157) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7499697157 : Int) * (7499697157 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (56245457446713882649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G027082F04AtanDown * q11EdgeS002G027082F04AtanDown) = N3.frac (56245457446713882649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082F04AtanDown ^ 2) = (q11EdgeS002G027082F04AtanDown * q11EdgeS002G027082F04AtanDown) := pow_two q11EdgeS002G027082F04AtanDown
  have hBridge10 : (q11EdgeS002G027082F04AtanDown ^ 2) = N3.frac (56245457446713882649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10008057988059715792538530159285136050430196690992875644923852217156674438354401 : Int) * (56245457446713882649 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (562907799691657699663941742669624261849469002846656304979091364296004306261406741708402872986688249 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082F04AtanP4 * (q11EdgeS002G027082F04AtanDown ^ 2)) = N3.frac (562907799691657699663941742669624261849469002846656304979091364296004306261406741708402872986688249) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (562907799691657699663941742669624261849469002846656304979091364296004306261406741708402872986688249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (562907799691657699663941742669624261849469002846656304979091364296004306261406741708402872986688249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082F04AtanP4 * (q11EdgeS002G027082F04AtanDown ^ 2)) = q11EdgeS002G027082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082F04AtanDown ^ 2) 4 q11EdgeS002G027082F04AtanP4 q11EdgeS002G027082F04AtanP5 q11EdgeS002G027082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_63d3e31db8013d94 : q11EdgeS002G027082F04AtanP6 = N3.frac (31661006693980475178833125769784774997702137757191428636084640794048019588415359817126787464434170262124699602933291601) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G027082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F04AtanP6_exact : (q11EdgeS002G027082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G027082F04AtanP6 := by
  have hBridge1 : q11EdgeS002G027082F04AtanP6 = N3.frac (31661006693980475178833125769784774997702137757191428636084640794048019588415359817126787464434170262124699602933291601) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_63d3e31db8013d94
  have hBridge2 : q11EdgeS002G027082F04AtanP5 = N3.frac (562907799691657699663941742669624261849469002846656304979091364296004306261406741708402872986688249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_43771fe8ae955e9e
  have hBridge3 : q11EdgeS002G027082F04AtanDown = N3.frac (7499697157) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7499697157 : Int) * (7499697157 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (56245457446713882649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G027082F04AtanDown * q11EdgeS002G027082F04AtanDown) = N3.frac (56245457446713882649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082F04AtanDown ^ 2) = (q11EdgeS002G027082F04AtanDown * q11EdgeS002G027082F04AtanDown) := pow_two q11EdgeS002G027082F04AtanDown
  have hBridge10 : (q11EdgeS002G027082F04AtanDown ^ 2) = N3.frac (56245457446713882649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (562907799691657699663941742669624261849469002846656304979091364296004306261406741708402872986688249 : Int) * (56245457446713882649 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (31661006693980475178833125769784774997702137757191428636084640794048019588415359817126787464434170262124699602933291601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082F04AtanP5 * (q11EdgeS002G027082F04AtanDown ^ 2)) = N3.frac (31661006693980475178833125769784774997702137757191428636084640794048019588415359817126787464434170262124699602933291601) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31661006693980475178833125769784774997702137757191428636084640794048019588415359817126787464434170262124699602933291601 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (31661006693980475178833125769784774997702137757191428636084640794048019588415359817126787464434170262124699602933291601 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082F04AtanP5 * (q11EdgeS002G027082F04AtanDown ^ 2)) = q11EdgeS002G027082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082F04AtanDown ^ 2) 5 q11EdgeS002G027082F04AtanP5 q11EdgeS002G027082F04AtanP6 q11EdgeS002G027082F04AtanP5_exact hBridge19
def q11EdgeS002G027082F04AtanSeries : QI := ⟨((62843535816867590467584723104001377752842906991669688096833350419340538237336296016044251349479843562515089224693525772827391270665513359513498449483843 : Rat) / (45045 * 2 ^ 494)), ((62843535818962979290727556672530093509402650252864746415648015139172926934322587118409806869027475778995353941016368915442242051640314594509653799987133 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G027082F04AtanShifted : QI := ⟨((62843535816867590467584723104001377752842906991669688096833350419340538237336296016044251349479843562515089224693525772827391270665513359513498449483843 : Rat) / (45045 * 2 ^ 494)), ((62843535818962979290727556672530093509402650252864746415648015139172926934322587118409806869027475778995353941016368915442242051640314594509653799987133 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G027082F04AtanPositive : QI := ⟨((67827625123319428749419189289692657764164375818710303845487937419956655567303410455735871743375395257774312975333179036830064255980354791886335574563435593078985571063 : Rat) / (859165191650390625 * 2 ^ 494)), ((67827625123359395119709227502245099826391369921362519729059482230159171331485768520664775110759558186974938826603367048035755028339433019177682630903938569749976728841 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS002G027082F04AtanValue : QI := ⟨((848558738975 : Rat) / 549755813888), ((26517460593 : Rat) / 17179869184)⟩
private theorem root158SharedFracBridge_9f3170943eb65933 : q11EdgeS002G027082F04AtanSeries.lo = N3.frac (62843535816867590467584723104001377752842906991669688096833350419340538237336296016044251349479843562515089224693525772827391270665513359513498449483843) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G027082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fd67b0055fddc9f9 : q11EdgeS002G027082F04AtanSeries.hi = N3.frac (62843535818962979290727556672530093509402650252864746415648015139172926934322587118409806869027475778995353941016368915442242051640314594509653799987133) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G027082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F04AtanSeries_exact : atser q11EdgeS002G027082F04AtanRatio = q11EdgeS002G027082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G027082F04AtanRatio q11EdgeS002G027082F04AtanDown q11EdgeS002G027082F04AtanUp q11EdgeS002G027082F04AtanH0 q11EdgeS002G027082F04AtanP6 q11EdgeS002G027082F04AtanSeries
    q11EdgeS002G027082F04AtanDown_exact q11EdgeS002G027082F04AtanUp_exact q11EdgeS002G027082F04AtanH0_exact q11EdgeS002G027082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082F04AtanDown = N3.frac (7499697157) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G027082F04AtanUp = N3.frac (29998788629) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G027082F04AtanH0 = N3.frac (8530880584194959569290252746460163525973971802897559594973417070722870459610095523007304361752956910223735649820905373) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_86a075ed61b874a8
  have hBridge7 : q11EdgeS002G027082F04AtanP6 = N3.frac (31661006693980475178833125769784774997702137757191428636084640794048019588415359817126787464434170262124699602933291601) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_63d3e31db8013d94
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (7499697157 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7499697157 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G027082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (7499697157 : Int) * (8530880584194959569290252746460163525973971802897559594973417070722870459610095523007304361752956910223735649820905373 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (63979020863993437415536053030438730209502091986188992056660207495875579520817116722396308612072350475948454486881391585054124561 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G027082F04AtanDown * q11EdgeS002G027082F04AtanH0) = N3.frac (63979020863993437415536053030438730209502091986188992056660207495875579520817116722396308612072350475948454486881391585054124561) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (7499697157 : Int) * (31661006693980475178833125769784774997702137757191428636084640794048019588415359817126787464434170262124699602933291601 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (237447961890603338712203859913078313552151404070430913646812368174488155028718984155637807855560185328510554391597835880671678357 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G027082F04AtanDown * q11EdgeS002G027082F04AtanP6) = N3.frac (237447961890603338712203859913078313552151404070430913646812368174488155028718984155637807855560185328510554391597835880671678357) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (237447961890603338712203859913078313552151404070430913646812368174488155028718984155637807855560185328510554391597835880671678357 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (237447961890603338712203859913078313552151404070430913646812368174488155028718984155637807855560185328510554391597835880671678357 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G027082F04AtanDown * q11EdgeS002G027082F04AtanP6) / (13 : Rat)) = N3.frac (237447961890603338712203859913078313552151404070430913646812368174488155028718984155637807855560185328510554391597835880671678357) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((63979020863993437415536053030438730209502091986188992056660207495875579520817116722396308612072350475948454486881391585054124561 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (237447961890603338712203859913078313552151404070430913646812368174488155028718984155637807855560185328510554391597835880671678357 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (62843535816867590467584723104001377752842906991669688096833350419340538237336296016044251349479843562515089224693525772827391270665513359513498449483843 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G027082F04AtanDown * q11EdgeS002G027082F04AtanH0) - ((q11EdgeS002G027082F04AtanDown * q11EdgeS002G027082F04AtanP6) / (13 : Rat))) = N3.frac (62843535816867590467584723104001377752842906991669688096833350419340538237336296016044251349479843562515089224693525772827391270665513359513498449483843) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((63979020863993437415536053030438730209502091986188992056660207495875579520817116722396308612072350475948454486881391585054124561 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (237447961890603338712203859913078313552151404070430913646812368174488155028718984155637807855560185328510554391597835880671678357 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (62843535816867590469230237479903258890118479740867320809749759649548624468908705727493454263828866122713659233132557857153969412599286362166553180497853 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G027082F04AtanDown * q11EdgeS002G027082F04AtanH0) + ((q11EdgeS002G027082F04AtanDown * q11EdgeS002G027082F04AtanP6) / (13 : Rat))) = N3.frac (62843535816867590469230237479903258890118479740867320809749759649548624468908705727493454263828866122713659233132557857153969412599286362166553180497853) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((29998788629 : Int) * 274877906944 - (7499697157 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G027082F04AtanUp - q11EdgeS002G027082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((62843535816867590469230237479903258890118479740867320809749759649548624468908705727493454263828866122713659233132557857153969412599286362166553180497853 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (62843535818962979290727556672530093509402650252864746415648015139172926934322587118409806869027475778995353941016368915442242051640314594509653799987133 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G027082F04AtanDown * q11EdgeS002G027082F04AtanH0) + ((q11EdgeS002G027082F04AtanDown * q11EdgeS002G027082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G027082F04AtanUp - q11EdgeS002G027082F04AtanDown)) = N3.frac (62843535818962979290727556672530093509402650252864746415648015139172926934322587118409806869027475778995353941016368915442242051640314594509653799987133) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G027082F04AtanSeries.lo = N3.frac (62843535816867590467584723104001377752842906991669688096833350419340538237336296016044251349479843562515089224693525772827391270665513359513498449483843) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9f3170943eb65933
  have hBridge52 : q11EdgeS002G027082F04AtanSeries.hi = N3.frac (62843535818962979290727556672530093509402650252864746415648015139172926934322587118409806869027475778995353941016368915442242051640314594509653799987133) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fd67b0055fddc9f9
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (62843535816867590467584723104001377752842906991669688096833350419340538237336296016044251349479843562515089224693525772827391270665513359513498449483843 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (62843535816867590467584723104001377752842906991669688096833350419340538237336296016044251349479843562515089224693525772827391270665513359513498449483843 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G027082F04AtanDown * q11EdgeS002G027082F04AtanH0) - ((q11EdgeS002G027082F04AtanDown * q11EdgeS002G027082F04AtanP6) / (13 : Rat))) = q11EdgeS002G027082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (62843535818962979290727556672530093509402650252864746415648015139172926934322587118409806869027475778995353941016368915442242051640314594509653799987133 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (62843535818962979290727556672530093509402650252864746415648015139172926934322587118409806869027475778995353941016368915442242051640314594509653799987133 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G027082F04AtanDown * q11EdgeS002G027082F04AtanH0) + ((q11EdgeS002G027082F04AtanDown * q11EdgeS002G027082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G027082F04AtanUp - q11EdgeS002G027082F04AtanDown)) = q11EdgeS002G027082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_884ab23e92d9c97d : q11EdgeS002G027082F04AtanShifted.lo = N3.frac (62843535816867590467584723104001377752842906991669688096833350419340538237336296016044251349479843562515089224693525772827391270665513359513498449483843) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G027082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c27969b72f02dc89 : q11EdgeS002G027082F04AtanShifted.hi = N3.frac (62843535818962979290727556672530093509402650252864746415648015139172926934322587118409806869027475778995353941016368915442242051640314594509653799987133) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G027082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F04AtanShifted_exact : atanS q11EdgeS002G027082F04AtanReduced = q11EdgeS002G027082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G027082F04AtanReduced q11EdgeS002G027082F04AtanRatio q11EdgeS002G027082F04AtanIndex q11EdgeS002G027082F04AtanSeries q11EdgeS002G027082F04AtanShifted
    q11EdgeS002G027082F04AtanIndex_exact q11EdgeS002G027082F04AtanRatio_exact q11EdgeS002G027082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082F04AtanSeries.lo = N3.frac (62843535816867590467584723104001377752842906991669688096833350419340538237336296016044251349479843562515089224693525772827391270665513359513498449483843) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9f3170943eb65933
  have hBridge5 : q11EdgeS002G027082F04AtanSeries.hi = N3.frac (62843535818962979290727556672530093509402650252864746415648015139172926934322587118409806869027475778995353941016368915442242051640314594509653799987133) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fd67b0055fddc9f9
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (62843535816867590467584723104001377752842906991669688096833350419340538237336296016044251349479843562515089224693525772827391270665513359513498449483843 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (62843535816867590467584723104001377752842906991669688096833350419340538237336296016044251349479843562515089224693525772827391270665513359513498449483843 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G027082F04AtanSeries.lo) = N3.frac (62843535816867590467584723104001377752842906991669688096833350419340538237336296016044251349479843562515089224693525772827391270665513359513498449483843) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (62843535818962979290727556672530093509402650252864746415648015139172926934322587118409806869027475778995353941016368915442242051640314594509653799987133 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (62843535818962979290727556672530093509402650252864746415648015139172926934322587118409806869027475778995353941016368915442242051640314594509653799987133 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G027082F04AtanSeries.hi) = N3.frac (62843535818962979290727556672530093509402650252864746415648015139172926934322587118409806869027475778995353941016368915442242051640314594509653799987133) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G027082F04AtanShifted.lo = N3.frac (62843535816867590467584723104001377752842906991669688096833350419340538237336296016044251349479843562515089224693525772827391270665513359513498449483843) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_884ab23e92d9c97d
  have hBridge17 : q11EdgeS002G027082F04AtanShifted.hi = N3.frac (62843535818962979290727556672530093509402650252864746415648015139172926934322587118409806869027475778995353941016368915442242051640314594509653799987133) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c27969b72f02dc89
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (62843535816867590467584723104001377752842906991669688096833350419340538237336296016044251349479843562515089224693525772827391270665513359513498449483843 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (62843535816867590467584723104001377752842906991669688096833350419340538237336296016044251349479843562515089224693525772827391270665513359513498449483843 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G027082F04AtanSeries.lo) = q11EdgeS002G027082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (62843535818962979290727556672530093509402650252864746415648015139172926934322587118409806869027475778995353941016368915442242051640314594509653799987133 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (62843535818962979290727556672530093509402650252864746415648015139172926934322587118409806869027475778995353941016368915442242051640314594509653799987133 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G027082F04AtanSeries.hi) = q11EdgeS002G027082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G027082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_28480f64746024fd : q11EdgeS002G027082F04AtanPositive.lo = N3.frac (67827625123319428749419189289692657764164375818710303845487937419956655567303410455735871743375395257774312975333179036830064255980354791886335574563435593078985571063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G027082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4e34c13c10ba30b1 : q11EdgeS002G027082F04AtanPositive.hi = N3.frac (67827625123359395119709227502245099826391369921362519729059482230159171331485768520664775110759558186974938826603367048035755028339433019177682630903938569749976728841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G027082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F04AtanPositive_exact : atanP q11EdgeS002G027082F04AtanMagnitude = q11EdgeS002G027082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G027082F04AtanMagnitude q11EdgeS002G027082F04AtanReduced q11EdgeS002G027082F04AtanShifted q11EdgeS002G027082F04AtanPositive
    q11EdgeS002G027082F04AtanReduced_exact q11EdgeS002G027082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082F04AtanMagnitude = N3.frac (34680527714149890336989) (946214477550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (946214477550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 946214477549999999999 rfl
  have hInt7 : (1 : Int) * 946214477550000000000 < (34680527714149890336989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33734313236599890336988 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G027082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G027082F04AtanShifted.lo = N3.frac (62843535816867590467584723104001377752842906991669688096833350419340538237336296016044251349479843562515089224693525772827391270665513359513498449483843) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_884ab23e92d9c97d
  have hBridge24 : q11EdgeS002G027082F04AtanShifted.hi = N3.frac (62843535818962979290727556672530093509402650252864746415648015139172926934322587118409806869027475778995353941016368915442242051640314594509653799987133) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c27969b72f02dc89
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (62843535818962979290727556672530093509402650252864746415648015139172926934322587118409806869027475778995353941016368915442242051640314594509653799987133 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (67827625123319428749419189289692657764164375818710303845487937419956655567303410455735871743375395257774312975333179036830064255980354791886335574563435593078985571063 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G027082F04AtanShifted.hi) = N3.frac (67827625123319428749419189289692657764164375818710303845487937419956655567303410455735871743375395257774312975333179036830064255980354791886335574563435593078985571063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (62843535816867590467584723104001377752842906991669688096833350419340538237336296016044251349479843562515089224693525772827391270665513359513498449483843 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (67827625123359395119709227502245099826391369921362519729059482230159171331485768520664775110759558186974938826603367048035755028339433019177682630903938569749976728841 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G027082F04AtanShifted.lo) = N3.frac (67827625123359395119709227502245099826391369921362519729059482230159171331485768520664775110759558186974938826603367048035755028339433019177682630903938569749976728841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G027082F04AtanPositive.lo = N3.frac (67827625123319428749419189289692657764164375818710303845487937419956655567303410455735871743375395257774312975333179036830064255980354791886335574563435593078985571063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_28480f64746024fd
  have hBridge46 : q11EdgeS002G027082F04AtanPositive.hi = N3.frac (67827625123359395119709227502245099826391369921362519729059482230159171331485768520664775110759558186974938826603367048035755028339433019177682630903938569749976728841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4e34c13c10ba30b1
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (67827625123319428749419189289692657764164375818710303845487937419956655567303410455735871743375395257774312975333179036830064255980354791886335574563435593078985571063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (67827625123319428749419189289692657764164375818710303845487937419956655567303410455735871743375395257774312975333179036830064255980354791886335574563435593078985571063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G027082F04AtanShifted.hi) = q11EdgeS002G027082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (67827625123359395119709227502245099826391369921362519729059482230159171331485768520664775110759558186974938826603367048035755028339433019177682630903938569749976728841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (67827625123359395119709227502245099826391369921362519729059482230159171331485768520664775110759558186974938826603367048035755028339433019177682630903938569749976728841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G027082F04AtanShifted.lo) = q11EdgeS002G027082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G027082F04AtanValue_exact : atanI q11EdgeS002G027082F04AtanArgument = q11EdgeS002G027082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G027082F04AtanArgument q11EdgeS002G027082F04AtanMagnitude q11EdgeS002G027082F04AtanPositive q11EdgeS002G027082F04AtanValue
    q11EdgeS002G027082F04AtanMagnitude_exact q11EdgeS002G027082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082F04AtanArgument = N3.frac (34680527714149890336989) (946214477550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (946214477550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 946214477549999999999 rfl
  have hInt7 : (0 : Int) * 946214477550000000000 ≤ (34680527714149890336989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34680527714149890336989 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G027082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G027082F04AtanPositive.lo = N3.frac (67827625123319428749419189289692657764164375818710303845487937419956655567303410455735871743375395257774312975333179036830064255980354791886335574563435593078985571063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_28480f64746024fd
  have hBridge10 : q11EdgeS002G027082F04AtanPositive.hi = N3.frac (67827625123359395119709227502245099826391369921362519729059482230159171331485768520664775110759558186974938826603367048035755028339433019177682630903938569749976728841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4e34c13c10ba30b1
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1697117477950 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (67827625123319428749419189289692657764164375818710303845487937419956655567303410455735871743375395257774312975333179036830064255980354791886335574563435593078985571063 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 28030012291861433237132210748576303660679087225661140967096620619161631019151261565427656848310172272756719193539899347661653428054417165159277997211384978296052645888 rfl
  have hInt13 : (67827625123319428749419189289692657764164375818710303845487937419956655567303410455735871743375395257774312975333179036830064255980354791886335574563435593078985571063 : Int) * 1099511627776 < ((1697117477950 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 15913476285946026157425304006434063915085163816946241998669231020314890848078845421547089530594513927522782091573776067440050967093564338472547308388615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS002G027082F04AtanPositive.lo) = N3.frac (1697117477950) 1099511627776 := root129_rdn_cert (1697117477950 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1697117477952 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (67827625123359395119709227502245099826391369921362519729059482230159171331485768520664775110759558186974938826603367048035755028339433019177682630903938569749976728841 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 28030012567952254163351743596698505499605161142165088822023849066130182823981193761621639877981858280507315290755413403592718292935944978219862289706226466087675887615 rfl
  have hInt17 : (67827625123359395119709227502245099826391369921362519729059482230159171331485768520664775110759558186974938826603367048035755028339433019177682630903938569749976728841 : Int) * 1099511627776 ≤ (1697117477952 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 15913476009855205231205771158311862076159089900442294143742002573346339043248913225353106500922827919772185994358262011508986102212036525411963015893773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS002G027082F04AtanPositive.hi) = N3.frac (1697117477952) 1099511627776 := root129_rup_cert (1697117477952 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G027082F04AtanValue.lo = N3.frac (848558738975) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G027082F04AtanValue.hi = N3.frac (26517460593) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1697117477950 : Int) * 549755813888 = (848558738975 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G027082F04AtanPositive.lo) = q11EdgeS002G027082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1697117477952 : Int) * 17179869184 = (26517460593 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G027082F04AtanPositive.hi) = q11EdgeS002G027082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G027082F04 : EV := ⟨⟨((7365689443469 : Rat) / 1099511627776), ((1841422360933 : Rat) / 274877906944)⟩, ⟨((4244789010395 : Rat) / 2199023255552), ((4244789010471 : Rat) / 2199023255552)⟩, ⟨((848558738975 : Rat) / 549755813888), ((26517460593 : Rat) / 17179869184)⟩⟩
theorem q11EdgeS002G027082F04AtU_exact : edge q11EdgeS002G027082F04U q11EdgeS002G027082Y = q11EdgeS002G027082F04 := by
  refine q11Edge082_exact q11EdgeS002G027082F04U q11EdgeS002G027082Y q11EdgeS002G027082F04LogArgument q11EdgeS002G027082F04AtanArgument q11EdgeS002G027082F04LogValue q11EdgeS002G027082F04AtanValue q11EdgeS002G027082F04
    q11EdgeS002G027082F04LogArgument_exact q11EdgeS002G027082F04AtanArgument_exact q11EdgeS002G027082F04LogValue_exact q11EdgeS002G027082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082F04U = N3.frac (34680527714149890336989) (5034145872028573805000) := rfl
  have hBridge5 : q11EdgeS002G027082Y = N3.frac (189242895510000000) (1006829174405714761) := rfl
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
  have hInt17 : 0 < (5034145872028573805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5034145872028573804999 rfl
  have hInt18 : (0 : Int) * 5034145872028573805000 ≤ (34680527714149890336989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34680527714149890336989 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G027082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006829174405714761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006829174405714760 rfl
  have hInt22 : (0 : Int) * 1006829174405714761 ≤ (189242895510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 189242895510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G027082F04LogValue.lo = N3.frac (4244789010395) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G027082F04LogValue.hi = N3.frac (4244789010471) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4244789010395 : Int) * (2199023255552 : Int) = (4244789010395 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F04LogValue.lo) = N3.frac (4244789010395) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4244789010471 : Int) * (2199023255552 : Int) = (4244789010471 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F04LogValue.hi) = N3.frac (4244789010471) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G027082F04AtanValue.lo = N3.frac (848558738975) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G027082F04AtanValue.hi = N3.frac (26517460593) (17179869184) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4244789010395 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2045765754843 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F04LogValue.lo) - (1 : Rat)) = N3.frac (2045765754843) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11070203844431936343038608015360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34680527714149890336989 : Int) * (2045765754843 : Int) * (11070203844431936343038608015360000 : Int) = (70948235957491431737295973228787727 : Int) * 5034145872028573805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G027082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F04LogValue.lo) - (1 : Rat))) = N3.frac (70948235957491431737295973228787727) (11070203844431936343038608015360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4324298376731225133999456256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (189242895510000000 : Int) * (848558738975 : Int) * (4324298376731225133999456256 : Int) = (1254560256046431949236328125 : Int) * 1006829174405714761 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G027082Y * q11EdgeS002G027082F04AtanValue.lo) = N3.frac (1254560256046431949236328125) (4324298376731225133999456256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11070203844431936343038608015360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4324298376731225133999456256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11070203844431936343038608015360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((70948235957491431737295973228787727 : Int) * 4324298376731225133999456256 + (1254560256046431949236328125 : Int) * 11070203844431936343038608015360000) * (11070203844431936343038608015360000 : Int) = (74159910212970297527340973228787727 : Int) * 11070203844431936343038608015360000 * 4324298376731225133999456256 := rfl
  have hBridge57 : ((q11EdgeS002G027082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082F04AtanValue.lo)) = N3.frac (74159910212970297527340973228787727) (11070203844431936343038608015360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4244789010471 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2045765754919 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F04LogValue.hi) - (1 : Rat)) = N3.frac (2045765754919) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11070203844431936343038608015360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34680527714149890336989 : Int) * (2045765754919 : Int) * (11070203844431936343038608015360000 : Int) = (70948235960127151843571364894398891 : Int) * 5034145872028573805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G027082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F04LogValue.hi) - (1 : Rat))) = N3.frac (70948235960127151843571364894398891) (11070203844431936343038608015360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (135134324272850785437483008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (189242895510000000 : Int) * (26517460593 : Int) * (135134324272850785437483008 : Int) = (39205008001497200292421875 : Int) * 1006829174405714761 * 17179869184 := rfl
  have hBridge72 : (q11EdgeS002G027082Y * q11EdgeS002G027082F04AtanValue.hi) = N3.frac (39205008001497200292421875) (135134324272850785437483008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11070203844431936343038608015360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (135134324272850785437483008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11070203844431936343038608015360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((70948235960127151843571364894398891 : Int) * 135134324272850785437483008 + (39205008001497200292421875 : Int) * 11070203844431936343038608015360000) * (11070203844431936343038608015360000 : Int) = (74159910215609802491526564894398891 : Int) * 11070203844431936343038608015360000 * 135134324272850785437483008 := rfl
  have hBridge77 : ((q11EdgeS002G027082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082F04AtanValue.hi)) = N3.frac (74159910215609802491526564894398891) (11070203844431936343038608015360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11070203844431936343038608015360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7365689443469 : Int) * 11070203844431936343038608015360000 ≤ (74159910212970297527340973228787727 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2725205219621594726991173257265152 rfl
  have hInt80 : (74159910212970297527340973228787727 : Int) * 1099511627776 < ((7365689443469 : Int)+1) * 11070203844431936343038608015360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8344998624810341616047434758094847 rfl
  have hBridge81 : (rdn ((q11EdgeS002G027082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082F04AtanValue.lo))) = N3.frac (7365689443469) 1099511627776 := root129_rdn_cert (7365689443469 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11070203844431936343038608015360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7365689443732 : Int)-1) * 11070203844431936343038608015360000 < (74159910215609802491526564894398891 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4498197672986747272665884751036415 rfl
  have hInt84 : (74159910215609802491526564894398891 : Int) * 1099511627776 ≤ (7365689443732 : Int) * 11070203844431936343038608015360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6572006171445189070372723264323584 rfl
  have hBridge85 : (rup ((q11EdgeS002G027082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082F04AtanValue.hi))) = N3.frac (7365689443732) 1099511627776 := root129_rup_cert (7365689443732 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G027082F04.g.lo = N3.frac (7365689443469) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7365689443469 : Int) * 1099511627776 = (7365689443469 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G027082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082F04AtanValue.lo))) = q11EdgeS002G027082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G027082F04.g.hi = N3.frac (1841422360933) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7365689443732 : Int) * 274877906944 = (1841422360933 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G027082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082F04AtanValue.hi))) = q11EdgeS002G027082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G027082F04.l.lo = N3.frac (4244789010395) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4244789010395 : Int) * 2199023255552 = (4244789010395 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F04LogValue.lo) = q11EdgeS002G027082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G027082F04.l.hi = N3.frac (4244789010471) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4244789010471 : Int) * 2199023255552 = (4244789010471 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F04LogValue.hi) = q11EdgeS002G027082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G027082F04.a.lo = N3.frac (848558738975) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (848558738975 : Int) * 549755813888 = (848558738975 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G027082F04AtanValue.lo = q11EdgeS002G027082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G027082F04.a.hi = N3.frac (26517460593) (17179869184) := rfl
  have hInt112 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (26517460593 : Int) * 17179869184 = (26517460593 : Int) * 17179869184 := rfl
  have hBridge115 : q11EdgeS002G027082F04AtanValue.hi = q11EdgeS002G027082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G027082F04_exact : edge (q11EdgeS002G027082X + frequencyEdge 4) q11EdgeS002G027082Y = q11EdgeS002G027082F04 := by
  rw [q11EdgeS002G027082F04U_exact]
  exact q11EdgeS002G027082F04AtU_exact

end Li2Lean.P0.Q11Data
end
