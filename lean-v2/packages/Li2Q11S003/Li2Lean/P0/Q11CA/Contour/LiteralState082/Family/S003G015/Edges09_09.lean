/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G015.Coordinates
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
def q11EdgeS003G015082F00U : Rat := ((14557938831055725144381 : Rat) / 5074153319198756845000)
def q11EdgeS003G015082F00LogArgument : Rat := ((213877920114811136901820088008938283295873161 : Rat) / 25747031906735761170500941393434354025000000)
def q11EdgeS003G015082F00AtanArgument : Rat := ((14557938831055725144381 : Rat) / 1394394888850000000000)
theorem q11EdgeS003G015082F00U_exact : q11EdgeS003G015082X + frequencyEdge 0 = q11EdgeS003G015082F00U := by
  have hBridge1 : q11EdgeS003G015082X = N3.frac (12020862171456346721881) (5074153319198756845000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12020862171456346721881 : Int) * 2 + (1 : Int) * 5074153319198756845000) * (5074153319198756845000 : Int) = (14557938831055725144381 : Int) * 5074153319198756845000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G015082X + frequencyEdge 0) = N3.frac (14557938831055725144381) (5074153319198756845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G015082F00U = N3.frac (14557938831055725144381) (5074153319198756845000) := rfl
  have hInt9 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14557938831055725144381 : Int) * 5074153319198756845000 = (14557938831055725144381 : Int) * 5074153319198756845000 := rfl
  have hBridge12 : (q11EdgeS003G015082X + frequencyEdge 0) = q11EdgeS003G015082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G015082F00LogArgument_exact : q11EdgeS003G015082F00U ^ 2 + q11EdgeS003G015082Y ^ 2 = q11EdgeS003G015082F00LogArgument := by
  have hBridge1 : q11EdgeS003G015082F00U = N3.frac (14557938831055725144381) (5074153319198756845000) := rfl
  have hInt2 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14557938831055725144381 : Int) * (14557938831055725144381 : Int) * (25747031906735761170500941393434354025000000 : Int) = (211933583008760133047497588008938283295873161 : Int) * 5074153319198756845000 * 5074153319198756845000 := rfl
  have hBridge6 : (q11EdgeS003G015082F00U * q11EdgeS003G015082F00U) = N3.frac (211933583008760133047497588008938283295873161) (25747031906735761170500941393434354025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F00U ^ 2) = (q11EdgeS003G015082F00U * q11EdgeS003G015082F00U) := pow_two q11EdgeS003G015082F00U
  have hBridge8 : (q11EdgeS003G015082F00U ^ 2) = N3.frac (211933583008760133047497588008938283295873161) (25747031906735761170500941393434354025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082Y = N3.frac (278878977770000000) (1014830663839751369) := rfl
  have hInt10 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1029881276269430446820037655737374161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (278878977770000000 : Int) * (278878977770000000 : Int) * (1029881276269430446820037655737374161 : Int) = (77773484242040154172900000000000000 : Int) * 1014830663839751369 * 1014830663839751369 := rfl
  have hBridge14 : (q11EdgeS003G015082Y * q11EdgeS003G015082Y) = N3.frac (77773484242040154172900000000000000) (1029881276269430446820037655737374161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G015082Y ^ 2) = (q11EdgeS003G015082Y * q11EdgeS003G015082Y) := pow_two q11EdgeS003G015082Y
  have hBridge16 : (q11EdgeS003G015082Y ^ 2) = N3.frac (77773484242040154172900000000000000) (1029881276269430446820037655737374161) := hBridge15.trans hBridge14
  have hInt17 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1029881276269430446820037655737374161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((211933583008760133047497588008938283295873161 : Int) * 1029881276269430446820037655737374161 + (77773484242040154172900000000000000 : Int) * 25747031906735761170500941393434354025000000) * (25747031906735761170500941393434354025000000 : Int) = (213877920114811136901820088008938283295873161 : Int) * 25747031906735761170500941393434354025000000 * 1029881276269430446820037655737374161 := rfl
  have hBridge21 : ((q11EdgeS003G015082F00U ^ 2) + (q11EdgeS003G015082Y ^ 2)) = N3.frac (213877920114811136901820088008938283295873161) (25747031906735761170500941393434354025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G015082F00LogArgument = N3.frac (213877920114811136901820088008938283295873161) (25747031906735761170500941393434354025000000) := rfl
  have hInt23 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (213877920114811136901820088008938283295873161 : Int) * 25747031906735761170500941393434354025000000 = (213877920114811136901820088008938283295873161 : Int) * 25747031906735761170500941393434354025000000 := rfl
  have hBridge26 : ((q11EdgeS003G015082F00U ^ 2) + (q11EdgeS003G015082Y ^ 2)) = q11EdgeS003G015082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G015082F00AtanArgument_exact : q11EdgeS003G015082F00U / q11EdgeS003G015082Y = q11EdgeS003G015082F00AtanArgument := by
  have hBridge1 : q11EdgeS003G015082F00U = N3.frac (14557938831055725144381) (5074153319198756845000) := rfl
  have hBridge2 : q11EdgeS003G015082Y = N3.frac (278878977770000000) (1014830663839751369) := rfl
  have hInt3 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (278878977770000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14557938831055725144381 : Int) * 1014830663839751369 * (1394394888850000000000 : Int) = (14557938831055725144381 : Int) * 5074153319198756845000 * (278878977770000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G015082F00U / q11EdgeS003G015082Y) = N3.frac (14557938831055725144381) (1394394888850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G015082F00AtanArgument = N3.frac (14557938831055725144381) (1394394888850000000000) := rfl
  have hInt10 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14557938831055725144381 : Int) * 1394394888850000000000 = (14557938831055725144381 : Int) * 1394394888850000000000 := rfl
  have hBridge13 : (q11EdgeS003G015082F00U / q11EdgeS003G015082Y) = q11EdgeS003G015082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G015082F00LogK : Int := 3
def q11EdgeS003G015082F00LogDown : Rat := ((1141691112895 : Rat) / 1099511627776)
def q11EdgeS003G015082F00LogUp : Rat := ((17838923639 : Rat) / 17179869184)
def q11EdgeS003G015082F00LogY : Rat := ((42179485119 : Rat) / 2241202740671)
theorem q11EdgeS003G015082F00LogK_exact : logRed q11EdgeS003G015082F00LogArgument = q11EdgeS003G015082F00LogK := by
  have hBridge1 : q11EdgeS003G015082F00LogArgument = N3.frac (213877920114811136901820088008938283295873161) (25747031906735761170500941393434354025000000) := rfl
  have hInt2 : (25747031906735761170500941393434354025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1127848095340024917192423164126255997223559 : Int) * 213877920114811136901820088008938283295873161 + (9368916996357508564011105519158127644112345 : Int) * 25747031906735761170500941393434354025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G015082F00LogArgument.num = (213877920114811136901820088008938283295873161 : Int) ∧ q11EdgeS003G015082F00LogArgument.den = (25747031906735761170500941393434354025000000 : Nat) := N3.canonical hInt2 (-1127848095340024917192423164126255997223559) (9368916996357508564011105519158127644112345) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 213877920114811136901820088008938283295873161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (213877920114811136901820088008938283295873161 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 213877920114811136901820088008938283295873161 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25747031906735761170500941393434354025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25747031906735761170500941393434354025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25747031906735761170500941393434354025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (205976255253886089364007531147474832200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (213877920114811136901820088008938283295873161 : Int) * 1 * (205976255253886089364007531147474832200000000 : Int) = (213877920114811136901820088008938283295873161 : Int) * 25747031906735761170500941393434354025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS003G015082F00LogArgument / pow2z (3 : Int)) = N3.frac (213877920114811136901820088008938283295873161) (205976255253886089364007531147474832200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (205976255253886089364007531147474832200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 205976255253886089364007531147474832199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (213877920114811136901820088008938283295873161 : Int) * 3 ≤ (4 : Int) * 205976255253886089364007531147474832200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 182271260671110946750569860563084478912380517 rfl
  have hBridge42 : (q11EdgeS003G015082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (205976255253886089364007531147474832200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 205976255253886089364007531147474832199999999 rfl
  have hInt45 : (2 : Int) * 205976255253886089364007531147474832200000000 ≤ (213877920114811136901820088008938283295873161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 229681249836661231977445201731865185487619483 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G015082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS003G015082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G015082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 213877920114811136901820088008938283295873161 : Int) - (Nat.log2 25747031906735761170500941393434354025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G015082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS003G015082F00LogDown_exact : rdn (q11EdgeS003G015082F00LogArgument / pow2z q11EdgeS003G015082F00LogK) = q11EdgeS003G015082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G015082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G015082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G015082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082F00LogArgument = N3.frac (213877920114811136901820088008938283295873161) (25747031906735761170500941393434354025000000) := rfl
  have hInt10 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (205976255253886089364007531147474832200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (213877920114811136901820088008938283295873161 : Int) * 1 * (205976255253886089364007531147474832200000000 : Int) = (213877920114811136901820088008938283295873161 : Int) * 25747031906735761170500941393434354025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082F00LogArgument / pow2z q11EdgeS003G015082F00LogK) = N3.frac (213877920114811136901820088008938283295873161) (205976255253886089364007531147474832200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (205976255253886089364007531147474832200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1141691112895 : Int) * 205976255253886089364007531147474832200000000 ≤ (213877920114811136901820088008938283295873161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27485802180205470881393160747148255340519936 rfl
  have hInt18 : (213877920114811136901820088008938283295873161 : Int) * 1099511627776 < ((1141691112895 : Int)+1) * 205976255253886089364007531147474832200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 178490453073680618482614370400326576859480063 rfl
  have hBridge19 : (rdn (q11EdgeS003G015082F00LogArgument / pow2z q11EdgeS003G015082F00LogK)) = N3.frac (1141691112895) 1099511627776 := root129_rdn_cert (1141691112895 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G015082F00LogDown = N3.frac (1141691112895) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1141691112895 : Int) * 1099511627776 = (1141691112895 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G015082F00LogArgument / pow2z q11EdgeS003G015082F00LogK)) = q11EdgeS003G015082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G015082F00LogUp_exact : rup (q11EdgeS003G015082F00LogArgument / pow2z q11EdgeS003G015082F00LogK) = q11EdgeS003G015082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G015082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G015082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G015082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082F00LogArgument = N3.frac (213877920114811136901820088008938283295873161) (25747031906735761170500941393434354025000000) := rfl
  have hInt10 : (25747031906735761170500941393434354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (205976255253886089364007531147474832200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (213877920114811136901820088008938283295873161 : Int) * 1 * (205976255253886089364007531147474832200000000 : Int) = (213877920114811136901820088008938283295873161 : Int) * 25747031906735761170500941393434354025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082F00LogArgument / pow2z q11EdgeS003G015082F00LogK) = N3.frac (213877920114811136901820088008938283295873161) (205976255253886089364007531147474832200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (205976255253886089364007531147474832200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1141691112896 : Int)-1) * 205976255253886089364007531147474832200000000 < (213877920114811136901820088008938283295873161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27485802180205470881393160747148255340519935 rfl
  have hInt18 : (213877920114811136901820088008938283295873161 : Int) * 1099511627776 ≤ (1141691112896 : Int) * 205976255253886089364007531147474832200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 178490453073680618482614370400326576859480064 rfl
  have hBridge19 : (rup (q11EdgeS003G015082F00LogArgument / pow2z q11EdgeS003G015082F00LogK)) = N3.frac (1141691112896) 1099511627776 := root129_rup_cert (1141691112896 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G015082F00LogUp = N3.frac (17838923639) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1141691112896 : Int) * 17179869184 = (17838923639 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G015082F00LogArgument / pow2z q11EdgeS003G015082F00LogK)) = q11EdgeS003G015082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G015082F00LogY_exact : logCoordinate q11EdgeS003G015082F00LogDown = q11EdgeS003G015082F00LogY := by
  have hBridge1 : q11EdgeS003G015082F00LogDown = N3.frac (1141691112895) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1141691112895 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (42179485119 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G015082F00LogDown - (1 : Rat)) = N3.frac (42179485119) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1141691112895 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2241202740671 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G015082F00LogDown + (1 : Rat)) = N3.frac (2241202740671) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2241202740671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2241202740671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42179485119 : Int) * 1099511627776 * (2241202740671 : Int) = (42179485119 : Int) * 1099511627776 * (2241202740671 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G015082F00LogDown - (1 : Rat)) / (q11EdgeS003G015082F00LogDown + (1 : Rat))) = N3.frac (42179485119) (2241202740671) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G015082F00LogDown = ((q11EdgeS003G015082F00LogDown - (1 : Rat)) / (q11EdgeS003G015082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G015082F00LogDown = N3.frac (42179485119) (2241202740671) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G015082F00LogY = N3.frac (42179485119) (2241202740671) := rfl
  have hInt23 : (2241202740671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2241202740671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42179485119 : Int) * 2241202740671 = (42179485119 : Int) * 2241202740671 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G015082F00LogDown = q11EdgeS003G015082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G015082F00LogH0 : Rat := ((1231185411580830334685503030537858518855645245471799004400172534756349049163879675346100749878055323500856178236754912768679692 : Rat) / 1231040038668847958548917989132052674609710194989358597052503224873748234350449800472390563017076121852034197890394713241872385)
def q11EdgeS003G015082F00LogH1 : Rat := ((245133234979047676915122957428214855042261571422936073288648858192728079671239356194983761524488192161 : Rat) / 735243414450755514374660497948521380819187806027225079738958972717906318395820658007897423775740557955)
def q11EdgeS003G015082F00LogH2 : Rat := ((9760846548008110982133946519759087124435975151046011807481144792801064907872 : Rat) / 48791885227366158291414363224257467924736648257479660993979436795700908195585)
def q11EdgeS003G015082F00LogH3 : Rat := ((277611161946188843978396055304235699650439265179191 : Rat) / 1942742784702565381560480192584049930890429152892237)
def q11EdgeS003G015082F00LogH4 : Rat := ((55268898953387353934830100 : Rat) / 497275982754328966075493859)
def q11EdgeS003G015082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G015082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G015082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G015082F00LogP1 : Rat := ((1779108964903942444161 : Rat) / 5022989724791201677530241)
def q11EdgeS003G015082F00LogP2 : Rat := ((3165228709001577507510921060763762602993921 : Rat) / 25230425775357991968317924579013635466109469518081)
def q11EdgeS003G015082F00LogP3 : Rat := ((5631286772156038609296909581245303052421584453376936444964945281 : Rat) / 126732169421730281276400943439629786817497787681765353231115420248573787521)
def q11EdgeS003G015082F00LogP4 : Rat := ((10018672780287793025124463433654336728074501055393068660673253895484569783272762954241 : Rat) / 636574384805848930194511253635083446596699399157770631808622487201650492117593643296880886385922561)
def q11EdgeS003G015082F00LogP5 : Rat := ((17824310559849118631038239078628145307842946893470245108983844816211589091189346280290432314920184540636801 : Rat) / 3197506593945059632594592179563773180804442064907424927409099285386359050260908572655559903940457459355932981533492761667201)
def q11EdgeS003G015082F00LogP6 : Rat := ((31711390710259576296934274338284782329666516650766683318278730698649583175049013068188267041959298428473443808680560923324168961 : Rat) / 16061042766338147736133190296973463048096038166567509847644377271847685399826460367025491348357494688049104613690281522277990495602275482535255325441)
theorem q11EdgeS003G015082F00LogH6_exact : hsum (q11EdgeS003G015082F00LogY ^ 2) 6 0 = q11EdgeS003G015082F00LogH6 := by
  have hBridge1 : q11EdgeS003G015082F00LogY = N3.frac (42179485119) (2241202740671) := rfl
  have hInt2 : (2241202740671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2241202740671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5022989724791201677530241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42179485119 : Int) * (42179485119 : Int) * (5022989724791201677530241 : Int) = (1779108964903942444161 : Int) * 2241202740671 * 2241202740671 := rfl
  have hBridge6 : (q11EdgeS003G015082F00LogY * q11EdgeS003G015082F00LogY) = N3.frac (1779108964903942444161) (5022989724791201677530241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F00LogY ^ 2) = (q11EdgeS003G015082F00LogY * q11EdgeS003G015082F00LogY) := pow_two q11EdgeS003G015082F00LogY
  have hBridge8 : (q11EdgeS003G015082F00LogY ^ 2) = N3.frac (1779108964903942444161) (5022989724791201677530241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G015082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G015082F00LogH5_exact : hsum (q11EdgeS003G015082F00LogY ^ 2) 5 1 = q11EdgeS003G015082F00LogH5 := by
  have hBridge1 : q11EdgeS003G015082F00LogY = N3.frac (42179485119) (2241202740671) := rfl
  have hInt2 : (2241202740671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2241202740671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5022989724791201677530241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42179485119 : Int) * (42179485119 : Int) * (5022989724791201677530241 : Int) = (1779108964903942444161 : Int) * 2241202740671 * 2241202740671 := rfl
  have hBridge6 : (q11EdgeS003G015082F00LogY * q11EdgeS003G015082F00LogY) = N3.frac (1779108964903942444161) (5022989724791201677530241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F00LogY ^ 2) = (q11EdgeS003G015082F00LogY * q11EdgeS003G015082F00LogY) := pow_two q11EdgeS003G015082F00LogY
  have hBridge8 : (q11EdgeS003G015082F00LogY ^ 2) = N3.frac (1779108964903942444161) (5022989724791201677530241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5022989724791201677530241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1779108964903942444161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5022989724791201677530241 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G015082F00LogY ^ 2) * q11EdgeS003G015082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G015082F00LogY ^ 2) * q11EdgeS003G015082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G015082F00LogY ^ 2) * q11EdgeS003G015082F00LogH6)) = q11EdgeS003G015082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082F00LogY ^ 2) 5 0 q11EdgeS003G015082F00LogH6 q11EdgeS003G015082F00LogH5 q11EdgeS003G015082F00LogH6_exact hBridge32
theorem q11EdgeS003G015082F00LogH4_exact : hsum (q11EdgeS003G015082F00LogY ^ 2) 4 2 = q11EdgeS003G015082F00LogH4 := by
  have hBridge1 : q11EdgeS003G015082F00LogY = N3.frac (42179485119) (2241202740671) := rfl
  have hInt2 : (2241202740671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2241202740671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5022989724791201677530241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42179485119 : Int) * (42179485119 : Int) * (5022989724791201677530241 : Int) = (1779108964903942444161 : Int) * 2241202740671 * 2241202740671 := rfl
  have hBridge6 : (q11EdgeS003G015082F00LogY * q11EdgeS003G015082F00LogY) = N3.frac (1779108964903942444161) (5022989724791201677530241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F00LogY ^ 2) = (q11EdgeS003G015082F00LogY * q11EdgeS003G015082F00LogY) := pow_two q11EdgeS003G015082F00LogY
  have hBridge8 : (q11EdgeS003G015082F00LogY ^ 2) = N3.frac (1779108964903942444161) (5022989724791201677530241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082F00LogH4 = N3.frac (55268898953387353934830100) (497275982754328966075493859) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5022989724791201677530241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55252886972703218452832651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1779108964903942444161 : Int) * (1 : Int) * (55252886972703218452832651 : Int) = (1779108964903942444161 : Int) * 5022989724791201677530241 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G015082F00LogY ^ 2) * q11EdgeS003G015082F00LogH5) = N3.frac (1779108964903942444161) (55252886972703218452832651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55252886972703218452832651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (497275982754328966075493859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55252886972703218452832651 + (1779108964903942444161 : Int) * 9) * (497275982754328966075493859 : Int) = (55268898953387353934830100 : Int) * 9 * 55252886972703218452832651 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G015082F00LogY ^ 2) * q11EdgeS003G015082F00LogH5)) = N3.frac (55268898953387353934830100) (497275982754328966075493859) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (497275982754328966075493859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (497275982754328966075493859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55268898953387353934830100 : Int) * 497275982754328966075493859 = (55268898953387353934830100 : Int) * 497275982754328966075493859 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G015082F00LogY ^ 2) * q11EdgeS003G015082F00LogH5)) = q11EdgeS003G015082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082F00LogY ^ 2) 4 1 q11EdgeS003G015082F00LogH5 q11EdgeS003G015082F00LogH4 q11EdgeS003G015082F00LogH5_exact hBridge32
theorem q11EdgeS003G015082F00LogH3_exact : hsum (q11EdgeS003G015082F00LogY ^ 2) 3 3 = q11EdgeS003G015082F00LogH3 := by
  have hBridge1 : q11EdgeS003G015082F00LogY = N3.frac (42179485119) (2241202740671) := rfl
  have hInt2 : (2241202740671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2241202740671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5022989724791201677530241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42179485119 : Int) * (42179485119 : Int) * (5022989724791201677530241 : Int) = (1779108964903942444161 : Int) * 2241202740671 * 2241202740671 := rfl
  have hBridge6 : (q11EdgeS003G015082F00LogY * q11EdgeS003G015082F00LogY) = N3.frac (1779108964903942444161) (5022989724791201677530241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F00LogY ^ 2) = (q11EdgeS003G015082F00LogY * q11EdgeS003G015082F00LogY) := pow_two q11EdgeS003G015082F00LogY
  have hBridge8 : (q11EdgeS003G015082F00LogY ^ 2) = N3.frac (1779108964903942444161) (5022989724791201677530241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082F00LogH3 = N3.frac (277611161946188843978396055304235699650439265179191) (1942742784702565381560480192584049930890429152892237) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082F00LogH4 = N3.frac (55268898953387353934830100) (497275982754328966075493859) := rfl
  have hInt19 : (5022989724791201677530241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (497275982754328966075493859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (277534683528937911651497170369149990127204164698891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1779108964903942444161 : Int) * (55268898953387353934830100 : Int) * (277534683528937911651497170369149990127204164698891 : Int) = (10925488178704618128412133583672789033585782900 : Int) * 5022989724791201677530241 * 497275982754328966075493859 := rfl
  have hBridge23 : ((q11EdgeS003G015082F00LogY ^ 2) * q11EdgeS003G015082F00LogH4) = N3.frac (10925488178704618128412133583672789033585782900) (277534683528937911651497170369149990127204164698891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (277534683528937911651497170369149990127204164698891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1942742784702565381560480192584049930890429152892237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 277534683528937911651497170369149990127204164698891 + (10925488178704618128412133583672789033585782900 : Int) * 7) * (1942742784702565381560480192584049930890429152892237 : Int) = (277611161946188843978396055304235699650439265179191 : Int) * 7 * 277534683528937911651497170369149990127204164698891 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G015082F00LogY ^ 2) * q11EdgeS003G015082F00LogH4)) = N3.frac (277611161946188843978396055304235699650439265179191) (1942742784702565381560480192584049930890429152892237) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1942742784702565381560480192584049930890429152892237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1942742784702565381560480192584049930890429152892237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (277611161946188843978396055304235699650439265179191 : Int) * 1942742784702565381560480192584049930890429152892237 = (277611161946188843978396055304235699650439265179191 : Int) * 1942742784702565381560480192584049930890429152892237 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G015082F00LogY ^ 2) * q11EdgeS003G015082F00LogH4)) = q11EdgeS003G015082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082F00LogY ^ 2) 3 2 q11EdgeS003G015082F00LogH4 q11EdgeS003G015082F00LogH3 q11EdgeS003G015082F00LogH4_exact hBridge32
theorem q11EdgeS003G015082F00LogH2_exact : hsum (q11EdgeS003G015082F00LogY ^ 2) 2 4 = q11EdgeS003G015082F00LogH2 := by
  have hBridge1 : q11EdgeS003G015082F00LogY = N3.frac (42179485119) (2241202740671) := rfl
  have hInt2 : (2241202740671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2241202740671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5022989724791201677530241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42179485119 : Int) * (42179485119 : Int) * (5022989724791201677530241 : Int) = (1779108964903942444161 : Int) * 2241202740671 * 2241202740671 := rfl
  have hBridge6 : (q11EdgeS003G015082F00LogY * q11EdgeS003G015082F00LogY) = N3.frac (1779108964903942444161) (5022989724791201677530241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F00LogY ^ 2) = (q11EdgeS003G015082F00LogY * q11EdgeS003G015082F00LogY) := pow_two q11EdgeS003G015082F00LogY
  have hBridge8 : (q11EdgeS003G015082F00LogY ^ 2) = N3.frac (1779108964903942444161) (5022989724791201677530241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082F00LogH2 = N3.frac (9760846548008110982133946519759087124435975151046011807481144792801064907872) (48791885227366158291414363224257467924736648257479660993979436795700908195585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082F00LogH3 = N3.frac (277611161946188843978396055304235699650439265179191) (1942742784702565381560480192584049930890429152892237) := rfl
  have hInt19 : (5022989724791201677530241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1942742784702565381560480192584049930890429152892237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9758377045473231658282872644851493584947329651495932198795887359140181639117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1779108964903942444161 : Int) * (277611161946188843978396055304235699650439265179191 : Int) * (9758377045473231658282872644851493584947329651495932198795887359140181639117 : Int) = (493900506975864770214774981518707897729099910015921737051486732176653751 : Int) * 5022989724791201677530241 * 1942742784702565381560480192584049930890429152892237 := rfl
  have hBridge23 : ((q11EdgeS003G015082F00LogY ^ 2) * q11EdgeS003G015082F00LogH3) = N3.frac (493900506975864770214774981518707897729099910015921737051486732176653751) (9758377045473231658282872644851493584947329651495932198795887359140181639117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9758377045473231658282872644851493584947329651495932198795887359140181639117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (48791885227366158291414363224257467924736648257479660993979436795700908195585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9758377045473231658282872644851493584947329651495932198795887359140181639117 + (493900506975864770214774981518707897729099910015921737051486732176653751 : Int) * 5) * (48791885227366158291414363224257467924736648257479660993979436795700908195585 : Int) = (9760846548008110982133946519759087124435975151046011807481144792801064907872 : Int) * 5 * 9758377045473231658282872644851493584947329651495932198795887359140181639117 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G015082F00LogY ^ 2) * q11EdgeS003G015082F00LogH3)) = N3.frac (9760846548008110982133946519759087124435975151046011807481144792801064907872) (48791885227366158291414363224257467924736648257479660993979436795700908195585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (48791885227366158291414363224257467924736648257479660993979436795700908195585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (48791885227366158291414363224257467924736648257479660993979436795700908195585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9760846548008110982133946519759087124435975151046011807481144792801064907872 : Int) * 48791885227366158291414363224257467924736648257479660993979436795700908195585 = (9760846548008110982133946519759087124435975151046011807481144792801064907872 : Int) * 48791885227366158291414363224257467924736648257479660993979436795700908195585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G015082F00LogY ^ 2) * q11EdgeS003G015082F00LogH3)) = q11EdgeS003G015082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082F00LogY ^ 2) 2 3 q11EdgeS003G015082F00LogH3 q11EdgeS003G015082F00LogH2 q11EdgeS003G015082F00LogH3_exact hBridge32
theorem q11EdgeS003G015082F00LogH1_exact : hsum (q11EdgeS003G015082F00LogY ^ 2) 1 5 = q11EdgeS003G015082F00LogH1 := by
  have hBridge1 : q11EdgeS003G015082F00LogY = N3.frac (42179485119) (2241202740671) := rfl
  have hInt2 : (2241202740671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2241202740671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5022989724791201677530241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42179485119 : Int) * (42179485119 : Int) * (5022989724791201677530241 : Int) = (1779108964903942444161 : Int) * 2241202740671 * 2241202740671 := rfl
  have hBridge6 : (q11EdgeS003G015082F00LogY * q11EdgeS003G015082F00LogY) = N3.frac (1779108964903942444161) (5022989724791201677530241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F00LogY ^ 2) = (q11EdgeS003G015082F00LogY * q11EdgeS003G015082F00LogY) := pow_two q11EdgeS003G015082F00LogY
  have hBridge8 : (q11EdgeS003G015082F00LogY ^ 2) = N3.frac (1779108964903942444161) (5022989724791201677530241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082F00LogH1 = N3.frac (245133234979047676915122957428214855042261571422936073288648858192728079671239356194983761524488192161) (735243414450755514374660497948521380819187806027225079738958972717906318395820658007897423775740557955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082F00LogH2 = N3.frac (9760846548008110982133946519759087124435975151046011807481144792801064907872) (48791885227366158291414363224257467924736648257479660993979436795700908195585) := rfl
  have hInt19 : (5022989724791201677530241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (48791885227366158291414363224257467924736648257479660993979436795700908195585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (245081138150251838124886832649507126939729268675741693246319657572635439465273552669299141258580185985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1779108964903942444161 : Int) * (9760846548008110982133946519759087124435975151046011807481144792801064907872 : Int) * (245081138150251838124886832649507126939729268675741693246319657572635439465273552669299141258580185985 : Int) = (17365609598612930078708259569242700844100915731460014109733540030880068655267841894873421969335392 : Int) * 5022989724791201677530241 * 48791885227366158291414363224257467924736648257479660993979436795700908195585 := rfl
  have hBridge23 : ((q11EdgeS003G015082F00LogY ^ 2) * q11EdgeS003G015082F00LogH2) = N3.frac (17365609598612930078708259569242700844100915731460014109733540030880068655267841894873421969335392) (245081138150251838124886832649507126939729268675741693246319657572635439465273552669299141258580185985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (245081138150251838124886832649507126939729268675741693246319657572635439465273552669299141258580185985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (735243414450755514374660497948521380819187806027225079738958972717906318395820658007897423775740557955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 245081138150251838124886832649507126939729268675741693246319657572635439465273552669299141258580185985 + (17365609598612930078708259569242700844100915731460014109733540030880068655267841894873421969335392 : Int) * 3) * (735243414450755514374660497948521380819187806027225079738958972717906318395820658007897423775740557955 : Int) = (245133234979047676915122957428214855042261571422936073288648858192728079671239356194983761524488192161 : Int) * 3 * 245081138150251838124886832649507126939729268675741693246319657572635439465273552669299141258580185985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G015082F00LogY ^ 2) * q11EdgeS003G015082F00LogH2)) = N3.frac (245133234979047676915122957428214855042261571422936073288648858192728079671239356194983761524488192161) (735243414450755514374660497948521380819187806027225079738958972717906318395820658007897423775740557955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (735243414450755514374660497948521380819187806027225079738958972717906318395820658007897423775740557955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (735243414450755514374660497948521380819187806027225079738958972717906318395820658007897423775740557955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (245133234979047676915122957428214855042261571422936073288648858192728079671239356194983761524488192161 : Int) * 735243414450755514374660497948521380819187806027225079738958972717906318395820658007897423775740557955 = (245133234979047676915122957428214855042261571422936073288648858192728079671239356194983761524488192161 : Int) * 735243414450755514374660497948521380819187806027225079738958972717906318395820658007897423775740557955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G015082F00LogY ^ 2) * q11EdgeS003G015082F00LogH2)) = q11EdgeS003G015082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082F00LogY ^ 2) 1 4 q11EdgeS003G015082F00LogH2 q11EdgeS003G015082F00LogH1 q11EdgeS003G015082F00LogH2_exact hBridge32
theorem q11EdgeS003G015082F00LogH0_exact : hsum (q11EdgeS003G015082F00LogY ^ 2) 0 6 = q11EdgeS003G015082F00LogH0 := by
  have hBridge1 : q11EdgeS003G015082F00LogY = N3.frac (42179485119) (2241202740671) := rfl
  have hInt2 : (2241202740671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2241202740671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5022989724791201677530241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42179485119 : Int) * (42179485119 : Int) * (5022989724791201677530241 : Int) = (1779108964903942444161 : Int) * 2241202740671 * 2241202740671 := rfl
  have hBridge6 : (q11EdgeS003G015082F00LogY * q11EdgeS003G015082F00LogY) = N3.frac (1779108964903942444161) (5022989724791201677530241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F00LogY ^ 2) = (q11EdgeS003G015082F00LogY * q11EdgeS003G015082F00LogY) := pow_two q11EdgeS003G015082F00LogY
  have hBridge8 : (q11EdgeS003G015082F00LogY ^ 2) = N3.frac (1779108964903942444161) (5022989724791201677530241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082F00LogH0 = N3.frac (1231185411580830334685503030537858518855645245471799004400172534756349049163879675346100749878055323500856178236754912768679692) (1231040038668847958548917989132052674609710194989358597052503224873748234350449800472390563017076121852034197890394713241872385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082F00LogH1 = N3.frac (245133234979047676915122957428214855042261571422936073288648858192728079671239356194983761524488192161) (735243414450755514374660497948521380819187806027225079738958972717906318395820658007897423775740557955) := rfl
  have hInt19 : (5022989724791201677530241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (735243414450755514374660497948521380819187806027225079738958972717906318395820658007897423775740557955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1231040038668847958548917989132052674609710194989358597052503224873748234350449800472390563017076121852034197890394713241872385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1779108964903942444161 : Int) * (245133234979047676915122957428214855042261571422936073288648858192728079671239356194983761524488192161 : Int) * (1231040038668847958548917989132052674609710194989358597052503224873748234350449800472390563017076121852034197890394713241872385 : Int) = (145372911982376136585041405805844245935050482440407347669309882600814813429874873710186860979201648821980346360199526807307 : Int) * 5022989724791201677530241 * 735243414450755514374660497948521380819187806027225079738958972717906318395820658007897423775740557955 := rfl
  have hBridge23 : ((q11EdgeS003G015082F00LogY ^ 2) * q11EdgeS003G015082F00LogH1) = N3.frac (145372911982376136585041405805844245935050482440407347669309882600814813429874873710186860979201648821980346360199526807307) (1231040038668847958548917989132052674609710194989358597052503224873748234350449800472390563017076121852034197890394713241872385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1231040038668847958548917989132052674609710194989358597052503224873748234350449800472390563017076121852034197890394713241872385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1231040038668847958548917989132052674609710194989358597052503224873748234350449800472390563017076121852034197890394713241872385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1231040038668847958548917989132052674609710194989358597052503224873748234350449800472390563017076121852034197890394713241872385 + (145372911982376136585041405805844245935050482440407347669309882600814813429874873710186860979201648821980346360199526807307 : Int) * 1) * (1231040038668847958548917989132052674609710194989358597052503224873748234350449800472390563017076121852034197890394713241872385 : Int) = (1231185411580830334685503030537858518855645245471799004400172534756349049163879675346100749878055323500856178236754912768679692 : Int) * 1 * 1231040038668847958548917989132052674609710194989358597052503224873748234350449800472390563017076121852034197890394713241872385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G015082F00LogY ^ 2) * q11EdgeS003G015082F00LogH1)) = N3.frac (1231185411580830334685503030537858518855645245471799004400172534756349049163879675346100749878055323500856178236754912768679692) (1231040038668847958548917989132052674609710194989358597052503224873748234350449800472390563017076121852034197890394713241872385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1231040038668847958548917989132052674609710194989358597052503224873748234350449800472390563017076121852034197890394713241872385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1231040038668847958548917989132052674609710194989358597052503224873748234350449800472390563017076121852034197890394713241872385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1231185411580830334685503030537858518855645245471799004400172534756349049163879675346100749878055323500856178236754912768679692 : Int) * 1231040038668847958548917989132052674609710194989358597052503224873748234350449800472390563017076121852034197890394713241872385 = (1231185411580830334685503030537858518855645245471799004400172534756349049163879675346100749878055323500856178236754912768679692 : Int) * 1231040038668847958548917989132052674609710194989358597052503224873748234350449800472390563017076121852034197890394713241872385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G015082F00LogY ^ 2) * q11EdgeS003G015082F00LogH1)) = q11EdgeS003G015082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082F00LogY ^ 2) 0 5 q11EdgeS003G015082F00LogH1 q11EdgeS003G015082F00LogH0 q11EdgeS003G015082F00LogH1_exact hBridge32
theorem q11EdgeS003G015082F00LogP0_exact : (q11EdgeS003G015082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G015082F00LogP0 := by
  have hBridge1 : q11EdgeS003G015082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G015082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G015082F00LogP1_exact : (q11EdgeS003G015082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G015082F00LogP1 := by
  have hBridge1 : q11EdgeS003G015082F00LogP1 = N3.frac (1779108964903942444161) (5022989724791201677530241) := rfl
  have hBridge2 : q11EdgeS003G015082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G015082F00LogY = N3.frac (42179485119) (2241202740671) := rfl
  have hInt4 : (2241202740671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2241202740671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5022989724791201677530241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (42179485119 : Int) * (42179485119 : Int) * (5022989724791201677530241 : Int) = (1779108964903942444161 : Int) * 2241202740671 * 2241202740671 := rfl
  have hBridge8 : (q11EdgeS003G015082F00LogY * q11EdgeS003G015082F00LogY) = N3.frac (1779108964903942444161) (5022989724791201677530241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082F00LogY ^ 2) = (q11EdgeS003G015082F00LogY * q11EdgeS003G015082F00LogY) := pow_two q11EdgeS003G015082F00LogY
  have hBridge10 : (q11EdgeS003G015082F00LogY ^ 2) = N3.frac (1779108964903942444161) (5022989724791201677530241) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5022989724791201677530241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5022989724791201677530241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1779108964903942444161 : Int) * (5022989724791201677530241 : Int) = (1779108964903942444161 : Int) * 1 * 5022989724791201677530241 := rfl
  have hBridge15 : (q11EdgeS003G015082F00LogP0 * (q11EdgeS003G015082F00LogY ^ 2)) = N3.frac (1779108964903942444161) (5022989724791201677530241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5022989724791201677530241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5022989724791201677530241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1779108964903942444161 : Int) * 5022989724791201677530241 = (1779108964903942444161 : Int) * 5022989724791201677530241 := rfl
  have hBridge19 : (q11EdgeS003G015082F00LogP0 * (q11EdgeS003G015082F00LogY ^ 2)) = q11EdgeS003G015082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082F00LogY ^ 2) 0 q11EdgeS003G015082F00LogP0 q11EdgeS003G015082F00LogP1 q11EdgeS003G015082F00LogP0_exact hBridge19
theorem q11EdgeS003G015082F00LogP2_exact : (q11EdgeS003G015082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G015082F00LogP2 := by
  have hBridge1 : q11EdgeS003G015082F00LogP2 = N3.frac (3165228709001577507510921060763762602993921) (25230425775357991968317924579013635466109469518081) := rfl
  have hBridge2 : q11EdgeS003G015082F00LogP1 = N3.frac (1779108964903942444161) (5022989724791201677530241) := rfl
  have hBridge3 : q11EdgeS003G015082F00LogY = N3.frac (42179485119) (2241202740671) := rfl
  have hInt4 : (2241202740671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2241202740671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5022989724791201677530241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (42179485119 : Int) * (42179485119 : Int) * (5022989724791201677530241 : Int) = (1779108964903942444161 : Int) * 2241202740671 * 2241202740671 := rfl
  have hBridge8 : (q11EdgeS003G015082F00LogY * q11EdgeS003G015082F00LogY) = N3.frac (1779108964903942444161) (5022989724791201677530241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082F00LogY ^ 2) = (q11EdgeS003G015082F00LogY * q11EdgeS003G015082F00LogY) := pow_two q11EdgeS003G015082F00LogY
  have hBridge10 : (q11EdgeS003G015082F00LogY ^ 2) = N3.frac (1779108964903942444161) (5022989724791201677530241) := hBridge9.trans hBridge8
  have hInt11 : (5022989724791201677530241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5022989724791201677530241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25230425775357991968317924579013635466109469518081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1779108964903942444161 : Int) * (1779108964903942444161 : Int) * (25230425775357991968317924579013635466109469518081 : Int) = (3165228709001577507510921060763762602993921 : Int) * 5022989724791201677530241 * 5022989724791201677530241 := rfl
  have hBridge15 : (q11EdgeS003G015082F00LogP1 * (q11EdgeS003G015082F00LogY ^ 2)) = N3.frac (3165228709001577507510921060763762602993921) (25230425775357991968317924579013635466109469518081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25230425775357991968317924579013635466109469518081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25230425775357991968317924579013635466109469518081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3165228709001577507510921060763762602993921 : Int) * 25230425775357991968317924579013635466109469518081 = (3165228709001577507510921060763762602993921 : Int) * 25230425775357991968317924579013635466109469518081 := rfl
  have hBridge19 : (q11EdgeS003G015082F00LogP1 * (q11EdgeS003G015082F00LogY ^ 2)) = q11EdgeS003G015082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082F00LogY ^ 2) 1 q11EdgeS003G015082F00LogP1 q11EdgeS003G015082F00LogP2 q11EdgeS003G015082F00LogP1_exact hBridge19
theorem q11EdgeS003G015082F00LogP3_exact : (q11EdgeS003G015082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G015082F00LogP3 := by
  have hBridge1 : q11EdgeS003G015082F00LogP3 = N3.frac (5631286772156038609296909581245303052421584453376936444964945281) (126732169421730281276400943439629786817497787681765353231115420248573787521) := rfl
  have hBridge2 : q11EdgeS003G015082F00LogP2 = N3.frac (3165228709001577507510921060763762602993921) (25230425775357991968317924579013635466109469518081) := rfl
  have hBridge3 : q11EdgeS003G015082F00LogY = N3.frac (42179485119) (2241202740671) := rfl
  have hInt4 : (2241202740671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2241202740671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5022989724791201677530241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (42179485119 : Int) * (42179485119 : Int) * (5022989724791201677530241 : Int) = (1779108964903942444161 : Int) * 2241202740671 * 2241202740671 := rfl
  have hBridge8 : (q11EdgeS003G015082F00LogY * q11EdgeS003G015082F00LogY) = N3.frac (1779108964903942444161) (5022989724791201677530241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082F00LogY ^ 2) = (q11EdgeS003G015082F00LogY * q11EdgeS003G015082F00LogY) := pow_two q11EdgeS003G015082F00LogY
  have hBridge10 : (q11EdgeS003G015082F00LogY ^ 2) = N3.frac (1779108964903942444161) (5022989724791201677530241) := hBridge9.trans hBridge8
  have hInt11 : (25230425775357991968317924579013635466109469518081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5022989724791201677530241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (126732169421730281276400943439629786817497787681765353231115420248573787521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3165228709001577507510921060763762602993921 : Int) * (1779108964903942444161 : Int) * (126732169421730281276400943439629786817497787681765353231115420248573787521 : Int) = (5631286772156038609296909581245303052421584453376936444964945281 : Int) * 25230425775357991968317924579013635466109469518081 * 5022989724791201677530241 := rfl
  have hBridge15 : (q11EdgeS003G015082F00LogP2 * (q11EdgeS003G015082F00LogY ^ 2)) = N3.frac (5631286772156038609296909581245303052421584453376936444964945281) (126732169421730281276400943439629786817497787681765353231115420248573787521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (126732169421730281276400943439629786817497787681765353231115420248573787521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (126732169421730281276400943439629786817497787681765353231115420248573787521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5631286772156038609296909581245303052421584453376936444964945281 : Int) * 126732169421730281276400943439629786817497787681765353231115420248573787521 = (5631286772156038609296909581245303052421584453376936444964945281 : Int) * 126732169421730281276400943439629786817497787681765353231115420248573787521 := rfl
  have hBridge19 : (q11EdgeS003G015082F00LogP2 * (q11EdgeS003G015082F00LogY ^ 2)) = q11EdgeS003G015082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082F00LogY ^ 2) 2 q11EdgeS003G015082F00LogP2 q11EdgeS003G015082F00LogP3 q11EdgeS003G015082F00LogP2_exact hBridge19
theorem q11EdgeS003G015082F00LogP4_exact : (q11EdgeS003G015082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G015082F00LogP4 := by
  have hBridge1 : q11EdgeS003G015082F00LogP4 = N3.frac (10018672780287793025124463433654336728074501055393068660673253895484569783272762954241) (636574384805848930194511253635083446596699399157770631808622487201650492117593643296880886385922561) := rfl
  have hBridge2 : q11EdgeS003G015082F00LogP3 = N3.frac (5631286772156038609296909581245303052421584453376936444964945281) (126732169421730281276400943439629786817497787681765353231115420248573787521) := rfl
  have hBridge3 : q11EdgeS003G015082F00LogY = N3.frac (42179485119) (2241202740671) := rfl
  have hInt4 : (2241202740671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2241202740671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5022989724791201677530241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (42179485119 : Int) * (42179485119 : Int) * (5022989724791201677530241 : Int) = (1779108964903942444161 : Int) * 2241202740671 * 2241202740671 := rfl
  have hBridge8 : (q11EdgeS003G015082F00LogY * q11EdgeS003G015082F00LogY) = N3.frac (1779108964903942444161) (5022989724791201677530241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082F00LogY ^ 2) = (q11EdgeS003G015082F00LogY * q11EdgeS003G015082F00LogY) := pow_two q11EdgeS003G015082F00LogY
  have hBridge10 : (q11EdgeS003G015082F00LogY ^ 2) = N3.frac (1779108964903942444161) (5022989724791201677530241) := hBridge9.trans hBridge8
  have hInt11 : (126732169421730281276400943439629786817497787681765353231115420248573787521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5022989724791201677530241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (636574384805848930194511253635083446596699399157770631808622487201650492117593643296880886385922561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5631286772156038609296909581245303052421584453376936444964945281 : Int) * (1779108964903942444161 : Int) * (636574384805848930194511253635083446596699399157770631808622487201650492117593643296880886385922561 : Int) = (10018672780287793025124463433654336728074501055393068660673253895484569783272762954241 : Int) * 126732169421730281276400943439629786817497787681765353231115420248573787521 * 5022989724791201677530241 := rfl
  have hBridge15 : (q11EdgeS003G015082F00LogP3 * (q11EdgeS003G015082F00LogY ^ 2)) = N3.frac (10018672780287793025124463433654336728074501055393068660673253895484569783272762954241) (636574384805848930194511253635083446596699399157770631808622487201650492117593643296880886385922561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (636574384805848930194511253635083446596699399157770631808622487201650492117593643296880886385922561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (636574384805848930194511253635083446596699399157770631808622487201650492117593643296880886385922561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10018672780287793025124463433654336728074501055393068660673253895484569783272762954241 : Int) * 636574384805848930194511253635083446596699399157770631808622487201650492117593643296880886385922561 = (10018672780287793025124463433654336728074501055393068660673253895484569783272762954241 : Int) * 636574384805848930194511253635083446596699399157770631808622487201650492117593643296880886385922561 := rfl
  have hBridge19 : (q11EdgeS003G015082F00LogP3 * (q11EdgeS003G015082F00LogY ^ 2)) = q11EdgeS003G015082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082F00LogY ^ 2) 3 q11EdgeS003G015082F00LogP3 q11EdgeS003G015082F00LogP4 q11EdgeS003G015082F00LogP3_exact hBridge19
theorem q11EdgeS003G015082F00LogP5_exact : (q11EdgeS003G015082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G015082F00LogP5 := by
  have hBridge1 : q11EdgeS003G015082F00LogP5 = N3.frac (17824310559849118631038239078628145307842946893470245108983844816211589091189346280290432314920184540636801) (3197506593945059632594592179563773180804442064907424927409099285386359050260908572655559903940457459355932981533492761667201) := rfl
  have hBridge2 : q11EdgeS003G015082F00LogP4 = N3.frac (10018672780287793025124463433654336728074501055393068660673253895484569783272762954241) (636574384805848930194511253635083446596699399157770631808622487201650492117593643296880886385922561) := rfl
  have hBridge3 : q11EdgeS003G015082F00LogY = N3.frac (42179485119) (2241202740671) := rfl
  have hInt4 : (2241202740671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2241202740671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5022989724791201677530241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (42179485119 : Int) * (42179485119 : Int) * (5022989724791201677530241 : Int) = (1779108964903942444161 : Int) * 2241202740671 * 2241202740671 := rfl
  have hBridge8 : (q11EdgeS003G015082F00LogY * q11EdgeS003G015082F00LogY) = N3.frac (1779108964903942444161) (5022989724791201677530241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082F00LogY ^ 2) = (q11EdgeS003G015082F00LogY * q11EdgeS003G015082F00LogY) := pow_two q11EdgeS003G015082F00LogY
  have hBridge10 : (q11EdgeS003G015082F00LogY ^ 2) = N3.frac (1779108964903942444161) (5022989724791201677530241) := hBridge9.trans hBridge8
  have hInt11 : (636574384805848930194511253635083446596699399157770631808622487201650492117593643296880886385922561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5022989724791201677530241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3197506593945059632594592179563773180804442064907424927409099285386359050260908572655559903940457459355932981533492761667201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10018672780287793025124463433654336728074501055393068660673253895484569783272762954241 : Int) * (1779108964903942444161 : Int) * (3197506593945059632594592179563773180804442064907424927409099285386359050260908572655559903940457459355932981533492761667201 : Int) = (17824310559849118631038239078628145307842946893470245108983844816211589091189346280290432314920184540636801 : Int) * 636574384805848930194511253635083446596699399157770631808622487201650492117593643296880886385922561 * 5022989724791201677530241 := rfl
  have hBridge15 : (q11EdgeS003G015082F00LogP4 * (q11EdgeS003G015082F00LogY ^ 2)) = N3.frac (17824310559849118631038239078628145307842946893470245108983844816211589091189346280290432314920184540636801) (3197506593945059632594592179563773180804442064907424927409099285386359050260908572655559903940457459355932981533492761667201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3197506593945059632594592179563773180804442064907424927409099285386359050260908572655559903940457459355932981533492761667201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3197506593945059632594592179563773180804442064907424927409099285386359050260908572655559903940457459355932981533492761667201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17824310559849118631038239078628145307842946893470245108983844816211589091189346280290432314920184540636801 : Int) * 3197506593945059632594592179563773180804442064907424927409099285386359050260908572655559903940457459355932981533492761667201 = (17824310559849118631038239078628145307842946893470245108983844816211589091189346280290432314920184540636801 : Int) * 3197506593945059632594592179563773180804442064907424927409099285386359050260908572655559903940457459355932981533492761667201 := rfl
  have hBridge19 : (q11EdgeS003G015082F00LogP4 * (q11EdgeS003G015082F00LogY ^ 2)) = q11EdgeS003G015082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082F00LogY ^ 2) 4 q11EdgeS003G015082F00LogP4 q11EdgeS003G015082F00LogP5 q11EdgeS003G015082F00LogP4_exact hBridge19
theorem q11EdgeS003G015082F00LogP6_exact : (q11EdgeS003G015082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G015082F00LogP6 := by
  have hBridge1 : q11EdgeS003G015082F00LogP6 = N3.frac (31711390710259576296934274338284782329666516650766683318278730698649583175049013068188267041959298428473443808680560923324168961) (16061042766338147736133190296973463048096038166567509847644377271847685399826460367025491348357494688049104613690281522277990495602275482535255325441) := rfl
  have hBridge2 : q11EdgeS003G015082F00LogP5 = N3.frac (17824310559849118631038239078628145307842946893470245108983844816211589091189346280290432314920184540636801) (3197506593945059632594592179563773180804442064907424927409099285386359050260908572655559903940457459355932981533492761667201) := rfl
  have hBridge3 : q11EdgeS003G015082F00LogY = N3.frac (42179485119) (2241202740671) := rfl
  have hInt4 : (2241202740671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2241202740671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5022989724791201677530241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (42179485119 : Int) * (42179485119 : Int) * (5022989724791201677530241 : Int) = (1779108964903942444161 : Int) * 2241202740671 * 2241202740671 := rfl
  have hBridge8 : (q11EdgeS003G015082F00LogY * q11EdgeS003G015082F00LogY) = N3.frac (1779108964903942444161) (5022989724791201677530241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082F00LogY ^ 2) = (q11EdgeS003G015082F00LogY * q11EdgeS003G015082F00LogY) := pow_two q11EdgeS003G015082F00LogY
  have hBridge10 : (q11EdgeS003G015082F00LogY ^ 2) = N3.frac (1779108964903942444161) (5022989724791201677530241) := hBridge9.trans hBridge8
  have hInt11 : (3197506593945059632594592179563773180804442064907424927409099285386359050260908572655559903940457459355932981533492761667201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5022989724791201677530241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16061042766338147736133190296973463048096038166567509847644377271847685399826460367025491348357494688049104613690281522277990495602275482535255325441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17824310559849118631038239078628145307842946893470245108983844816211589091189346280290432314920184540636801 : Int) * (1779108964903942444161 : Int) * (16061042766338147736133190296973463048096038166567509847644377271847685399826460367025491348357494688049104613690281522277990495602275482535255325441 : Int) = (31711390710259576296934274338284782329666516650766683318278730698649583175049013068188267041959298428473443808680560923324168961 : Int) * 3197506593945059632594592179563773180804442064907424927409099285386359050260908572655559903940457459355932981533492761667201 * 5022989724791201677530241 := rfl
  have hBridge15 : (q11EdgeS003G015082F00LogP5 * (q11EdgeS003G015082F00LogY ^ 2)) = N3.frac (31711390710259576296934274338284782329666516650766683318278730698649583175049013068188267041959298428473443808680560923324168961) (16061042766338147736133190296973463048096038166567509847644377271847685399826460367025491348357494688049104613690281522277990495602275482535255325441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16061042766338147736133190296973463048096038166567509847644377271847685399826460367025491348357494688049104613690281522277990495602275482535255325441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16061042766338147736133190296973463048096038166567509847644377271847685399826460367025491348357494688049104613690281522277990495602275482535255325441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31711390710259576296934274338284782329666516650766683318278730698649583175049013068188267041959298428473443808680560923324168961 : Int) * 16061042766338147736133190296973463048096038166567509847644377271847685399826460367025491348357494688049104613690281522277990495602275482535255325441 = (31711390710259576296934274338284782329666516650766683318278730698649583175049013068188267041959298428473443808680560923324168961 : Int) * 16061042766338147736133190296973463048096038166567509847644377271847685399826460367025491348357494688049104613690281522277990495602275482535255325441 := rfl
  have hBridge19 : (q11EdgeS003G015082F00LogP5 * (q11EdgeS003G015082F00LogY ^ 2)) = q11EdgeS003G015082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082F00LogY ^ 2) 5 q11EdgeS003G015082F00LogP5 q11EdgeS003G015082F00LogP6 q11EdgeS003G015082F00LogP5_exact hBridge19
def q11EdgeS003G015082F00LogPositive : QI := ⟨((2327760707847 : Rat) / 1099511627776), ((2327760707849 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G015082F00LogPositive_exact : logPos q11EdgeS003G015082F00LogArgument q11EdgeS003G015082F00LogK = q11EdgeS003G015082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G015082F00LogArgument q11EdgeS003G015082F00LogK q11EdgeS003G015082F00LogDown q11EdgeS003G015082F00LogUp q11EdgeS003G015082F00LogY q11EdgeS003G015082F00LogH0 q11EdgeS003G015082F00LogP6 q11EdgeS003G015082F00LogPositive
    q11EdgeS003G015082F00LogDown_exact q11EdgeS003G015082F00LogUp_exact q11EdgeS003G015082F00LogY_exact q11EdgeS003G015082F00LogH0_exact q11EdgeS003G015082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082F00LogDown = N3.frac (1141691112895) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G015082F00LogUp = N3.frac (17838923639) (17179869184) := rfl
  have hBridge6 : q11EdgeS003G015082F00LogY = N3.frac (42179485119) (2241202740671) := rfl
  have hBridge7 : q11EdgeS003G015082F00LogH0 = N3.frac (1231185411580830334685503030537858518855645245471799004400172534756349049163879675346100749878055323500856178236754912768679692) (1231040038668847958548917989132052674609710194989358597052503224873748234350449800472390563017076121852034197890394713241872385) := rfl
  have hBridge8 : q11EdgeS003G015082F00LogP6 = N3.frac (31711390710259576296934274338284782329666516650766683318278730698649583175049013068188267041959298428473443808680560923324168961) (16061042766338147736133190296973463048096038166567509847644377271847685399826460367025491348357494688049104613690281522277990495602275482535255325441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1141691112895 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1141691112894 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G015082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2241202740671 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2241202740670 rfl
  have hInt15 : (0 : Int) * 2241202740671 ≤ (42179485119 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42179485119 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G015082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2241202740671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1231040038668847958548917989132052674609710194989358597052503224873748234350449800472390563017076121852034197890394713241872385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2759010308540355863290038401464370646867218264279200299394485770068110360786675278300326840300987738867810996648369797783653524577631270335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42179485119 : Int) * (1231185411580830334685503030537858518855645245471799004400172534756349049163879675346100749878055323500856178236754912768679692 : Int) * (2759010308540355863290038401464370646867218264279200299394485770068110360786675278300326840300987738867810996648369797783653524577631270335 : Int) = (51930766746503523367530964621601005962199069540520848240256092950787935009977662158567407754156175582263094153696415501976668157991503348 : Int) * 2241202740671 * 1231040038668847958548917989132052674609710194989358597052503224873748234350449800472390563017076121852034197890394713241872385 := rfl
  have hBridge21 : (q11EdgeS003G015082F00LogY * q11EdgeS003G015082F00LogH0) = N3.frac (51930766746503523367530964621601005962199069540520848240256092950787935009977662158567407754156175582263094153696415501976668157991503348) (2759010308540355863290038401464370646867218264279200299394485770068110360786675278300326840300987738867810996648369797783653524577631270335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2759010308540355863290038401464370646867218264279200299394485770068110360786675278300326840300987738867810996648369797783653524577631270335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2759010308540355863290038401464370646867218264279200299394485770068110360786675278300326840300987738867810996648369797783653524577631270335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (51930766746503523367530964621601005962199069540520848240256092950787935009977662158567407754156175582263094153696415501976668157991503348 : Int) * (2759010308540355863290038401464370646867218264279200299394485770068110360786675278300326840300987738867810996648369797783653524577631270335 : Int) = (103861533493007046735061929243202011924398139081041696480512185901575870019955324317134815508312351164526188307392831003953336315983006696 : Int) * 1 * 2759010308540355863290038401464370646867218264279200299394485770068110360786675278300326840300987738867810996648369797783653524577631270335 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G015082F00LogY * q11EdgeS003G015082F00LogH0)) = N3.frac (103861533493007046735061929243202011924398139081041696480512185901575870019955324317134815508312351164526188307392831003953336315983006696) (2759010308540355863290038401464370646867218264279200299394485770068110360786675278300326840300987738867810996648369797783653524577631270335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2241202740671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (16061042766338147736133190296973463048096038166567509847644377271847685399826460367025491348357494688049104613690281522277990495602275482535255325441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (35996053065951196168959400229463709779950786227328121075284359995028134530158855402362491766059216289138977450430249654886982241886309384241963230759117231710911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42179485119 : Int) * (31711390710259576296934274338284782329666516650766683318278730698649583175049013068188267041959298428473443808680560923324168961 : Int) * (35996053065951196168959400229463709779950786227328121075284359995028134530158855402362491766059216289138977450430249654886982241886309384241963230759117231710911 : Int) = (1337570132566188639043784349772746548258322991303579038964323262197898566927532618805283541986720376667475709014924402489924684703541191359 : Int) * 2241202740671 * 16061042766338147736133190296973463048096038166567509847644377271847685399826460367025491348357494688049104613690281522277990495602275482535255325441 := rfl
  have hBridge31 : (q11EdgeS003G015082F00LogY * q11EdgeS003G015082F00LogP6) = N3.frac (1337570132566188639043784349772746548258322991303579038964323262197898566927532618805283541986720376667475709014924402489924684703541191359) (35996053065951196168959400229463709779950786227328121075284359995028134530158855402362491766059216289138977450430249654886982241886309384241963230759117231710911) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2241202740671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2241202740671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5022989724791201677530241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (42179485119 : Int) * (42179485119 : Int) * (5022989724791201677530241 : Int) = (1779108964903942444161 : Int) * 2241202740671 * 2241202740671 := rfl
  have hBridge36 : (q11EdgeS003G015082F00LogY * q11EdgeS003G015082F00LogY) = N3.frac (1779108964903942444161) (5022989724791201677530241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G015082F00LogY ^ 2) = (q11EdgeS003G015082F00LogY * q11EdgeS003G015082F00LogY) := pow_two q11EdgeS003G015082F00LogY
  have hBridge38 : (q11EdgeS003G015082F00LogY ^ 2) = N3.frac (1779108964903942444161) (5022989724791201677530241) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5022989724791201677530241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5022989724791201677530241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5022989724791201677530241 - (1779108964903942444161 : Int) * 1) * (5022989724791201677530241 : Int) = (5021210615826297735086080 : Int) * 1 * 5022989724791201677530241 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G015082F00LogY ^ 2)) = N3.frac (5021210615826297735086080) (5022989724791201677530241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (35996053065951196168959400229463709779950786227328121075284359995028134530158855402362491766059216289138977450430249654886982241886309384241963230759117231710911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5022989724791201677530241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (35983303507576685677027201190857692592854881814092249843734116322915802705564730856870664490870912091543910855810069004096276044243891235684459874710716080455680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5021210615826297735086080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1337570132566188639043784349772746548258322991303579038964323262197898566927532618805283541986720376667475709014924402489924684703541191359 : Int) * 5022989724791201677530241 * (35983303507576685677027201190857692592854881814092249843734116322915802705564730856870664490870912091543910855810069004096276044243891235684459874710716080455680 : Int) = (1337570132566188639043784349772746548258322991303579038964323262197898566927532618805283541986720376667475709014924402489924684703541191359 : Int) * 35996053065951196168959400229463709779950786227328121075284359995028134530158855402362491766059216289138977450430249654886982241886309384241963230759117231710911 * (5021210615826297735086080 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G015082F00LogY * q11EdgeS003G015082F00LogP6) / ((1 : Rat) - (q11EdgeS003G015082F00LogY ^ 2))) = N3.frac (1337570132566188639043784349772746548258322991303579038964323262197898566927532618805283541986720376667475709014924402489924684703541191359) (35983303507576685677027201190857692592854881814092249843734116322915802705564730856870664490870912091543910855810069004096276044243891235684459874710716080455680) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (35983303507576685677027201190857692592854881814092249843734116322915802705564730856870664490870912091543910855810069004096276044243891235684459874710716080455680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (17991651753788342838513600595428846296427440907046124921867058161457901352782365428435332245435456045771955427905034502048138022121945617842229937355358040227840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1337570132566188639043784349772746548258322991303579038964323262197898566927532618805283541986720376667475709014924402489924684703541191359 : Int) * (17991651753788342838513600595428846296427440907046124921867058161457901352782365428435332245435456045771955427905034502048138022121945617842229937355358040227840 : Int) = (1337570132566188639043784349772746548258322991303579038964323262197898566927532618805283541986720376667475709014924402489924684703541191359 : Int) * 1 * 35983303507576685677027201190857692592854881814092249843734116322915802705564730856870664490870912091543910855810069004096276044243891235684459874710716080455680 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G015082F00LogY * q11EdgeS003G015082F00LogP6) / ((1 : Rat) - (q11EdgeS003G015082F00LogY ^ 2)))) = N3.frac (1337570132566188639043784349772746548258322991303579038964323262197898566927532618805283541986720376667475709014924402489924684703541191359) (17991651753788342838513600595428846296427440907046124921867058161457901352782365428435332245435456045771955427905034502048138022121945617842229937355358040227840) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS003G015082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G015082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G015082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G015082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((17838923639 : Int) * 1099511627776 - (1141691112895 : Int) * 17179869184) * (1099511627776 : Int) = (1 : Int) * 17179869184 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G015082F00LogUp - q11EdgeS003G015082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1141691112895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1141691112895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1141691112895 : Int) = (1 : Int) * 1099511627776 * (1141691112895 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G015082F00LogUp - q11EdgeS003G015082F00LogDown) / q11EdgeS003G015082F00LogDown) = N3.frac (1) (1141691112895) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2759010308540355863290038401464370646867218264279200299394485770068110360786675278300326840300987738867810996648369797783653524577631270335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (17991651753788342838513600595428846296427440907046124921867058161457901352782365428435332245435456045771955427905034502048138022121945617842229937355358040227840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (277071437008340479713109449169604232964982589968510323796752695686451680832848427597904116579706023104888113589737531331541325540677962514770341035272513819508736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((103861533493007046735061929243202011924398139081041696480512185901575870019955324317134815508312351164526188307392831003953336315983006696 : Int) * 17991651753788342838513600595428846296427440907046124921867058161457901352782365428435332245435456045771955427905034502048138022121945617842229937355358040227840 - (1337570132566188639043784349772746548258322991303579038964323262197898566927532618805283541986720376667475709014924402489924684703541191359 : Int) * 2759010308540355863290038401464370646867218264279200299394485770068110360786675278300326840300987738867810996648369797783653524577631270335) * (277071437008340479713109449169604232964982589968510323796752695686451680832848427597904116579706023104888113589737531331541325540677962514770341035272513819508736 : Int) = (10430212691021711224454057693111355148268460339209517990614578936740862159909419413312474405912541446956535484119362405134844745636843366561286839085054481180905 : Int) * 2759010308540355863290038401464370646867218264279200299394485770068110360786675278300326840300987738867810996648369797783653524577631270335 * 17991651753788342838513600595428846296427440907046124921867058161457901352782365428435332245435456045771955427905034502048138022121945617842229937355358040227840 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G015082F00LogY * q11EdgeS003G015082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G015082F00LogY * q11EdgeS003G015082F00LogP6) / ((1 : Rat) - (q11EdgeS003G015082F00LogY ^ 2))))) = N3.frac (10430212691021711224454057693111355148268460339209517990614578936740862159909419413312474405912541446956535484119362405134844745636843366561286839085054481180905) (277071437008340479713109449169604232964982589968510323796752695686451680832848427597904116579706023104888113589737531331541325540677962514770341035272513819508736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G015082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (277071437008340479713109449169604232964982589968510323796752695686451680832848427597904116579706023104888113589737531331541325540677962514770341035272513819508736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (132117956642313232285074925026704899294368071541075860880256984561181869903969014929725702562191974213069969935292020478983557482089024789223833577762848768000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((10430212691021711224454057693111355148268460339209517990614578936740862159909419413312474405912541446956535484119362405134844745636843366561286839085054481180905 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 277071437008340479713109449169604232964982589968510323796752695686451680832848427597904116579706023104888113589737531331541325540677962514770341035272513819508736) * (132117956642313232285074925026704899294368071541075860880256984561181869903969014929725702562191974213069969935292020478983557482089024789223833577762848768000000000000000000000 : Int) = (279705080422922509089548698916833280684886956745885639290923744244061442234274539566223065617116448753464337580658664789441329495124090674652737221076938185101639087693273072893 : Int) * 277071437008340479713109449169604232964982589968510323796752695686451680832848427597904116579706023104888113589737531331541325540677962514770341035272513819508736 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G015082F00LogY * q11EdgeS003G015082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G015082F00LogY * q11EdgeS003G015082F00LogP6) / ((1 : Rat) - (q11EdgeS003G015082F00LogY ^ 2))))) + ((q11EdgeS003G015082F00LogK : Rat) * L2.lo)) = N3.frac (279705080422922509089548698916833280684886956745885639290923744244061442234274539566223065617116448753464337580658664789441329495124090674652737221076938185101639087693273072893) (132117956642313232285074925026704899294368071541075860880256984561181869903969014929725702562191974213069969935292020478983557482089024789223833577762848768000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2759010308540355863290038401464370646867218264279200299394485770068110360786675278300326840300987738867810996648369797783653524577631270335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (17991651753788342838513600595428846296427440907046124921867058161457901352782365428435332245435456045771955427905034502048138022121945617842229937355358040227840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1385357185041702398565547245848021164824912949842551618983763478432258404164242137989520582898530115524440567948687656657706627703389812573851705176362569097543680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((103861533493007046735061929243202011924398139081041696480512185901575870019955324317134815508312351164526188307392831003953336315983006696 : Int) * 17991651753788342838513600595428846296427440907046124921867058161457901352782365428435332245435456045771955427905034502048138022121945617842229937355358040227840 + (1337570132566188639043784349772746548258322991303579038964323262197898566927532618805283541986720376667475709014924402489924684703541191359 : Int) * 2759010308540355863290038401464370646867218264279200299394485770068110360786675278300326840300987738867810996648369797783653524577631270335) * (1385357185041702398565547245848021164824912949842551618983763478432258404164242137989520582898530115524440567948687656657706627703389812573851705176362569097543680 : Int) = (52151063455108556122476274265971968791755044485912592921504676424365061971547602848940848408869547258078691086062766963681014987372515190789882596869617749373811 : Int) * 2759010308540355863290038401464370646867218264279200299394485770068110360786675278300326840300987738867810996648369797783653524577631270335 * 17991651753788342838513600595428846296427440907046124921867058161457901352782365428435332245435456045771955427905034502048138022121945617842229937355358040227840 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G015082F00LogY * q11EdgeS003G015082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G015082F00LogY * q11EdgeS003G015082F00LogP6) / ((1 : Rat) - (q11EdgeS003G015082F00LogY ^ 2))))) = N3.frac (52151063455108556122476274265971968791755044485912592921504676424365061971547602848940848408869547258078691086062766963681014987372515190789882596869617749373811) (1385357185041702398565547245848021164824912949842551618983763478432258404164242137989520582898530115524440567948687656657706627703389812573851705176362569097543680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1385357185041702398565547245848021164824912949842551618983763478432258404164242137989520582898530115524440567948687656657706627703389812573851705176362569097543680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1141691112895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (277071437008340479713109449169604232964982589968510323796752695686451680832848427597904116579706023104888113589737531331541325540677962514770341035272513819508736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((52151063455108556122476274265971968791755044485912592921504676424365061971547602848940848408869547258078691086062766963681014987372515190789882596869617749373811 : Int) * 1141691112895 + (1 : Int) * 1385357185041702398565547245848021164824912949842551618983763478432258404164242137989520582898530115524440567948687656657706627703389812573851705176362569097543680) * (277071437008340479713109449169604232964982589968510323796752695686451680832848427597904116579706023104888113589737531331541325540677962514770341035272513819508736 : Int) = (10430212691264396337726772506780980625998980029342868122596191354995154602006005120282327119784719865597511163336006552113383954007135105669396597847871913940759 : Int) * 1385357185041702398565547245848021164824912949842551618983763478432258404164242137989520582898530115524440567948687656657706627703389812573851705176362569097543680 * 1141691112895 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G015082F00LogY * q11EdgeS003G015082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G015082F00LogY * q11EdgeS003G015082F00LogP6) / ((1 : Rat) - (q11EdgeS003G015082F00LogY ^ 2))))) + ((q11EdgeS003G015082F00LogUp - q11EdgeS003G015082F00LogDown) / q11EdgeS003G015082F00LogDown)) = N3.frac (10430212691264396337726772506780980625998980029342868122596191354995154602006005120282327119784719865597511163336006552113383954007135105669396597847871913940759) (277071437008340479713109449169604232964982589968510323796752695686451680832848427597904116579706023104888113589737531331541325540677962514770341035272513819508736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G015082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (277071437008340479713109449169604232964982589968510323796752695686451680832848427597904116579706023104888113589737531331541325540677962514770341035272513819508736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (132117956642313232285074925026704899294368071541075860880256984561181869903969014929725702562191974213069969935292020478983557482089024789223833577762848768000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((10430212691264396337726772506780980625998980029342868122596191354995154602006005120282327119784719865597511163336006552113383954007135105669396597847871913940759 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 277071437008340479713109449169604232964982589968510323796752695686451680832848427597904116579706023104888113589737531331541325540677962514770341035272513819508736) * (132117956642313232285074925026704899294368071541075860880256984561181869903969014929725702562191974213069969935292020478983557482089024789223833577762848768000000000000000000000 : Int) = (279705080423038230369696217611088464341994237495035993118818222178021318968763429162222405558318003863172497994856473158264001170395842237297091915150067514928072757310838962947 : Int) * 277071437008340479713109449169604232964982589968510323796752695686451680832848427597904116579706023104888113589737531331541325540677962514770341035272513819508736 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G015082F00LogY * q11EdgeS003G015082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G015082F00LogY * q11EdgeS003G015082F00LogP6) / ((1 : Rat) - (q11EdgeS003G015082F00LogY ^ 2))))) + ((q11EdgeS003G015082F00LogUp - q11EdgeS003G015082F00LogDown) / q11EdgeS003G015082F00LogDown)) + ((q11EdgeS003G015082F00LogK : Rat) * L2.hi)) = N3.frac (279705080423038230369696217611088464341994237495035993118818222178021318968763429162222405558318003863172497994856473158264001170395842237297091915150067514928072757310838962947) (132117956642313232285074925026704899294368071541075860880256984561181869903969014929725702562191974213069969935292020478983557482089024789223833577762848768000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (132117956642313232285074925026704899294368071541075860880256984561181869903969014929725702562191974213069969935292020478983557482089024789223833577762848768000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2327760707847 : Int) * 132117956642313232285074925026704899294368071541075860880256984561181869903969014929725702562191974213069969935292020478983557482089024789223833577762848768000000000000000000000 ≤ (279705080422922509089548698916833280684886956745885639290923744244061442234274539566223065617116448753464337580658664789441329495124090674652737221076938185101639087693273072893 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14213496759304921677236733609284903208541188954053567074246805799413229357227467275193102147935916961215840067786739251687825165652298784111712736342502819298285381851931475968 rfl
  have hInt114 : (279705080422922509089548698916833280684886956745885639290923744244061442234274539566223065617116448753464337580658664789441329495124090674652737221076938185101639087693273072893 : Int) * 1099511627776 < ((2327760707847 : Int)+1) * 132117956642313232285074925026704899294368071541075860880256984561181869903969014929725702562191974213069969935292020478983557482089024789223833577762848768000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117904459883008310607838191417419996085826882587022293806010178761768640546741547654532600414256057251854129867505281227295732316436726005112120841420345948701714618148068524031 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G015082F00LogY * q11EdgeS003G015082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G015082F00LogY * q11EdgeS003G015082F00LogP6) / ((1 : Rat) - (q11EdgeS003G015082F00LogY ^ 2))))) + ((q11EdgeS003G015082F00LogK : Rat) * L2.lo))) = N3.frac (2327760707847) 1099511627776 := root129_rdn_cert (2327760707847 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (132117956642313232285074925026704899294368071541075860880256984561181869903969014929725702562191974213069969935292020478983557482089024789223833577762848768000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2327760707849 : Int)-1) * 132117956642313232285074925026704899294368071541075860880256984561181869903969014929725702562191974213069969935292020478983557482089024789223833577762848768000000000000000000000 < (279705080423038230369696217611088464341994237495035993118818222178021318968763429162222405558318003863172497994856473158264001170395842237297091915150067514928072757310838962947 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9332433220312482320068851334438891873507383687587694123927319048421718537243728517561387563533660073304530988425821143956715477329338652340808178209725685401152558059720015871 rfl
  have hInt118 : (279705080423038230369696217611088464341994237495035993118818222178021318968763429162222405558318003863172497994856473158264001170395842237297091915150067514928072757310838962947 : Int) * 1099511627776 ≤ (2327760707849 : Int) * 132117956642313232285074925026704899294368071541075860880256984561181869903969014929725702562191974213069969935292020478983557482089024789223833577762848768000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 122785523422000749965006073692266007420860687853488166756329665512760151366725286412164314998658314139765438946866199335026842004759686136883025399553123082598847441940279984128 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G015082F00LogY * q11EdgeS003G015082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G015082F00LogY * q11EdgeS003G015082F00LogP6) / ((1 : Rat) - (q11EdgeS003G015082F00LogY ^ 2))))) + ((q11EdgeS003G015082F00LogUp - q11EdgeS003G015082F00LogDown) / q11EdgeS003G015082F00LogDown)) + ((q11EdgeS003G015082F00LogK : Rat) * L2.hi))) = N3.frac (2327760707849) 1099511627776 := root129_rup_cert (2327760707849 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G015082F00LogPositive.lo = N3.frac (2327760707847) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G015082F00LogPositive.hi = N3.frac (2327760707849) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2327760707847 : Int) * 1099511627776 = (2327760707847 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G015082F00LogY * q11EdgeS003G015082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G015082F00LogY * q11EdgeS003G015082F00LogP6) / ((1 : Rat) - (q11EdgeS003G015082F00LogY ^ 2))))) + ((q11EdgeS003G015082F00LogK : Rat) * L2.lo))) = q11EdgeS003G015082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2327760707849 : Int) * 1099511627776 = (2327760707849 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G015082F00LogY * q11EdgeS003G015082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G015082F00LogY * q11EdgeS003G015082F00LogP6) / ((1 : Rat) - (q11EdgeS003G015082F00LogY ^ 2))))) + ((q11EdgeS003G015082F00LogUp - q11EdgeS003G015082F00LogDown) / q11EdgeS003G015082F00LogDown)) + ((q11EdgeS003G015082F00LogK : Rat) * L2.hi))) = q11EdgeS003G015082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G015082F00LogValue : QI := ⟨((2327760707847 : Rat) / 1099511627776), ((2327760707849 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G015082F00LogValue_exact : logI q11EdgeS003G015082F00LogArgument = q11EdgeS003G015082F00LogValue := by
  refine q11LogI082_exact q11EdgeS003G015082F00LogArgument q11EdgeS003G015082F00LogK q11EdgeS003G015082F00LogPositive q11EdgeS003G015082F00LogValue q11EdgeS003G015082F00LogK_exact q11EdgeS003G015082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082F00LogArgument = N3.frac (213877920114811136901820088008938283295873161) (25747031906735761170500941393434354025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25747031906735761170500941393434354025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25747031906735761170500941393434354024999999 rfl
  have hInt7 : (0 : Int) * 25747031906735761170500941393434354025000000 < (213877920114811136901820088008938283295873161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 213877920114811136901820088008938283295873160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G015082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G015082F00LogPositive.lo = N3.frac (2327760707847) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G015082F00LogPositive.hi = N3.frac (2327760707849) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G015082F00LogValue.lo = N3.frac (2327760707847) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G015082F00LogValue.hi = N3.frac (2327760707849) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2327760707847 : Int) * 1099511627776 = (2327760707847 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G015082F00LogPositive.lo = q11EdgeS003G015082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2327760707849 : Int) * 1099511627776 = (2327760707849 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G015082F00LogPositive.hi = q11EdgeS003G015082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G015082F00AtanMagnitude : Rat := ((14557938831055725144381 : Rat) / 1394394888850000000000)
def q11EdgeS003G015082F00AtanReduced : Rat := ((1394394888850000000000 : Rat) / 14557938831055725144381)
def q11EdgeS003G015082F00AtanRatio : Rat := ((1394394888850000000000 : Rat) / 14557938831055725144381)
def q11EdgeS003G015082F00AtanDown : Rat := ((105313905477 : Rat) / 1099511627776)
def q11EdgeS003G015082F00AtanUp : Rat := ((52656952739 : Rat) / 549755813888)
def q11EdgeS003G015082F00AtanIndex : Nat := 0
theorem q11EdgeS003G015082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G015082F00AtanArgument = q11EdgeS003G015082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G015082F00AtanArgument = N3.frac (14557938831055725144381) (1394394888850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1394394888850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1394394888849999999999 rfl
  have hInt5 : (0 : Int) * 1394394888850000000000 ≤ (14557938831055725144381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14557938831055725144381 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G015082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G015082F00AtanMagnitude = N3.frac (14557938831055725144381) (1394394888850000000000) := rfl
  have hInt8 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14557938831055725144381 : Int) * 1394394888850000000000 = (14557938831055725144381 : Int) * 1394394888850000000000 := rfl
  have hBridge11 : q11EdgeS003G015082F00AtanArgument = q11EdgeS003G015082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G015082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G015082F00AtanMagnitude = q11EdgeS003G015082F00AtanReduced := by
  have hBridge1 : q11EdgeS003G015082F00AtanMagnitude = N3.frac (14557938831055725144381) (1394394888850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1394394888850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1394394888849999999999 rfl
  have hInt5 : (1 : Int) * 1394394888850000000000 < (14557938831055725144381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13163543942205725144380 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G015082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1394394888850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14557938831055725144381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14557938831055725144381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1394394888850000000000 * (14557938831055725144381 : Int) = (1394394888850000000000 : Int) * 1 * (14557938831055725144381 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G015082F00AtanMagnitude) = N3.frac (1394394888850000000000) (14557938831055725144381) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G015082F00AtanReduced = N3.frac (1394394888850000000000) (14557938831055725144381) := rfl
  have hInt14 : (14557938831055725144381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (14557938831055725144381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1394394888850000000000 : Int) * 14557938831055725144381 = (1394394888850000000000 : Int) * 14557938831055725144381 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G015082F00AtanMagnitude) = q11EdgeS003G015082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G015082F00AtanIndex_exact : atIdx q11EdgeS003G015082F00AtanReduced = q11EdgeS003G015082F00AtanIndex := by
  have hBridge1 : q11EdgeS003G015082F00AtanReduced = N3.frac (1394394888850000000000) (14557938831055725144381) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (14557938831055725144381 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14557938831055725144380 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1394394888850000000000 : Int) * 8 < (1 : Int) * 14557938831055725144381 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3402779720255725144380 rfl
  have hBridge13 : q11EdgeS003G015082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G015082F00AtanIndex]
theorem q11EdgeS003G015082F00AtanRatio_exact : (q11EdgeS003G015082F00AtanReduced - (q11EdgeS003G015082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G015082F00AtanReduced * ((q11EdgeS003G015082F00AtanIndex : Rat) / 4)) = q11EdgeS003G015082F00AtanRatio := by
  have hBridge1 : q11EdgeS003G015082F00AtanReduced = N3.frac (1394394888850000000000) (14557938831055725144381) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G015082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G015082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G015082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G015082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (14557938831055725144381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14557938831055725144381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1394394888850000000000 : Int) * 1 - (0 : Int) * 14557938831055725144381) * (14557938831055725144381 : Int) = (1394394888850000000000 : Int) * 14557938831055725144381 * 1 := rfl
  have hBridge16 : (q11EdgeS003G015082F00AtanReduced - ((q11EdgeS003G015082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (1394394888850000000000) (14557938831055725144381) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (14557938831055725144381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1394394888850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 14557938831055725144381 * 1 := rfl
  have hBridge22 : (q11EdgeS003G015082F00AtanReduced * ((q11EdgeS003G015082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G015082F00AtanReduced * ((q11EdgeS003G015082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (14557938831055725144381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14557938831055725144381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1394394888850000000000 : Int) * 1 * (14557938831055725144381 : Int) = (1394394888850000000000 : Int) * 14557938831055725144381 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G015082F00AtanReduced - ((q11EdgeS003G015082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G015082F00AtanReduced * ((q11EdgeS003G015082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1394394888850000000000) (14557938831055725144381) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G015082F00AtanRatio = N3.frac (1394394888850000000000) (14557938831055725144381) := rfl
  have hInt35 : (14557938831055725144381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (14557938831055725144381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1394394888850000000000 : Int) * 14557938831055725144381 = (1394394888850000000000 : Int) * 14557938831055725144381 := rfl
  have hBridge38 : ((q11EdgeS003G015082F00AtanReduced - ((q11EdgeS003G015082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G015082F00AtanReduced * ((q11EdgeS003G015082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G015082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G015082F00AtanDown_exact : rdn q11EdgeS003G015082F00AtanRatio = q11EdgeS003G015082F00AtanDown := by
  have hBridge1 : q11EdgeS003G015082F00AtanRatio = N3.frac (1394394888850000000000) (14557938831055725144381) := rfl
  have hInt2 : 0 < (14557938831055725144381 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (105313905477 : Int) * 14557938831055725144381 ≤ (1394394888850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8247582722567188325263 rfl
  have hInt4 : (1394394888850000000000 : Int) * 1099511627776 < ((105313905477 : Int)+1) * 14557938831055725144381 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6310356108488536819117 rfl
  have hBridge5 : (rdn q11EdgeS003G015082F00AtanRatio) = N3.frac (105313905477) 1099511627776 := root129_rdn_cert (105313905477 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G015082F00AtanDown = N3.frac (105313905477) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (105313905477 : Int) * 1099511627776 = (105313905477 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G015082F00AtanRatio) = q11EdgeS003G015082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G015082F00AtanUp_exact : rup q11EdgeS003G015082F00AtanRatio = q11EdgeS003G015082F00AtanUp := by
  have hBridge1 : q11EdgeS003G015082F00AtanRatio = N3.frac (1394394888850000000000) (14557938831055725144381) := rfl
  have hInt2 : 0 < (14557938831055725144381 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((105313905478 : Int)-1) * 14557938831055725144381 < (1394394888850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8247582722567188325262 rfl
  have hInt4 : (1394394888850000000000 : Int) * 1099511627776 ≤ (105313905478 : Int) * 14557938831055725144381 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6310356108488536819118 rfl
  have hBridge5 : (rup q11EdgeS003G015082F00AtanRatio) = N3.frac (105313905478) 1099511627776 := root129_rup_cert (105313905478 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G015082F00AtanUp = N3.frac (52656952739) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (105313905478 : Int) * 549755813888 = (52656952739 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G015082F00AtanRatio) = q11EdgeS003G015082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G015082F00AtanH0 : Rat := ((90103870713330601243126535181634662970825453961209128138469718306378622010139443102496338846155076290194548706634887307647 : Rat) / (35 * 2 ^ 400))
def q11EdgeS003G015082F00AtanH1 : Rat := ((74350705054140130720670748631303669386301750224175940725810552674227089129152177641925528157741691 : Rat) / (105 * 2 ^ 320))
def q11EdgeS003G015082F00AtanH2 : Rat := ((12287455722398274156930475584743820641066607011581742976592472341922018287 : Rat) / (35 * 2 ^ 240))
def q11EdgeS003G015082F00AtanH3 : Rat := ((1451151302198380980536745332399477334980256238501 : Rat) / (7 * 2 ^ 160))
def q11EdgeS003G015082F00AtanH4 : Rat := ((1199851349779959500580925 : Rat) / (9 * 2 ^ 80))
def q11EdgeS003G015082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G015082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G015082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G015082F00AtanP1 : Rat := ((11091018686818490597529 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G015082F00AtanP2 : Rat := ((123010695511356955619688815712031379460905841 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G015082F00AtanP3 : Rat := ((1364313922594999417665589797378119857868442216386899885695696266889 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G015082F00AtanP4 : Rat := ((15131631210187774269210089869564196782724780111675683859825154208737314325203672267917281 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G015082F00AtanP5 : Rat := ((167825204514238495859374157956972146957957007309353521119509955853825089192063383473925207012505467902034998649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G015082F00AtanP6 : Rat := ((1861352479386554062560138108830647012794422586887906715870105943589616973591253337638751743326130886657364008840560111293290717738321 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G015082F00AtanH6_exact : hsum (-q11EdgeS003G015082F00AtanDown ^ 2) 6 0 = q11EdgeS003G015082F00AtanH6 := by
  have hBridge1 : q11EdgeS003G015082F00AtanDown = N3.frac (105313905477) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105313905477 : Int) * (105313905477 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11091018686818490597529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G015082F00AtanDown * q11EdgeS003G015082F00AtanDown) = N3.frac (11091018686818490597529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F00AtanDown ^ 2) = (q11EdgeS003G015082F00AtanDown * q11EdgeS003G015082F00AtanDown) := pow_two q11EdgeS003G015082F00AtanDown
  have hBridge8 : (q11EdgeS003G015082F00AtanDown ^ 2) = N3.frac (11091018686818490597529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082F00AtanDown ^ 2)) = N3.frac (-11091018686818490597529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11091018686818490597529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G015082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G015082F00AtanH5_exact : hsum (-q11EdgeS003G015082F00AtanDown ^ 2) 5 1 = q11EdgeS003G015082F00AtanH5 := by
  have hBridge1 : q11EdgeS003G015082F00AtanDown = N3.frac (105313905477) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105313905477 : Int) * (105313905477 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11091018686818490597529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G015082F00AtanDown * q11EdgeS003G015082F00AtanDown) = N3.frac (11091018686818490597529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F00AtanDown ^ 2) = (q11EdgeS003G015082F00AtanDown * q11EdgeS003G015082F00AtanDown) := pow_two q11EdgeS003G015082F00AtanDown
  have hBridge8 : (q11EdgeS003G015082F00AtanDown ^ 2) = N3.frac (11091018686818490597529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082F00AtanDown ^ 2)) = N3.frac (-11091018686818490597529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11091018686818490597529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-11091018686818490597529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G015082F00AtanDown ^ 2)) * q11EdgeS003G015082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G015082F00AtanDown ^ 2)) * q11EdgeS003G015082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G015082F00AtanDown ^ 2)) * q11EdgeS003G015082F00AtanH6)) = q11EdgeS003G015082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082F00AtanDown ^ 2) 5 0 q11EdgeS003G015082F00AtanH6 q11EdgeS003G015082F00AtanH5 q11EdgeS003G015082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d0d2bd1dea7998e7 : q11EdgeS003G015082F00AtanH4 = N3.frac (1199851349779959500580925) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G015082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F00AtanH4_exact : hsum (-q11EdgeS003G015082F00AtanDown ^ 2) 4 2 = q11EdgeS003G015082F00AtanH4 := by
  have hBridge1 : q11EdgeS003G015082F00AtanDown = N3.frac (105313905477) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105313905477 : Int) * (105313905477 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11091018686818490597529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G015082F00AtanDown * q11EdgeS003G015082F00AtanDown) = N3.frac (11091018686818490597529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F00AtanDown ^ 2) = (q11EdgeS003G015082F00AtanDown * q11EdgeS003G015082F00AtanDown) := pow_two q11EdgeS003G015082F00AtanDown
  have hBridge8 : (q11EdgeS003G015082F00AtanDown ^ 2) = N3.frac (11091018686818490597529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082F00AtanDown ^ 2)) = N3.frac (-11091018686818490597529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11091018686818490597529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082F00AtanH4 = N3.frac (1199851349779959500580925) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d0d2bd1dea7998e7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-11091018686818490597529 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-1008274426074408236139 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G015082F00AtanDown ^ 2)) * q11EdgeS003G015082F00AtanH5) = N3.frac (-1008274426074408236139) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-1008274426074408236139 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1199851349779959500580925 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G015082F00AtanDown ^ 2)) * q11EdgeS003G015082F00AtanH5)) = N3.frac (1199851349779959500580925) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1199851349779959500580925 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1199851349779959500580925 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G015082F00AtanDown ^ 2)) * q11EdgeS003G015082F00AtanH5)) = q11EdgeS003G015082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082F00AtanDown ^ 2) 4 1 q11EdgeS003G015082F00AtanH5 q11EdgeS003G015082F00AtanH4 q11EdgeS003G015082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_934418aeb1a2b7e9 : q11EdgeS003G015082F00AtanH3 = N3.frac (1451151302198380980536745332399477334980256238501) (((7 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G015082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F00AtanH3_exact : hsum (-q11EdgeS003G015082F00AtanDown ^ 2) 3 3 = q11EdgeS003G015082F00AtanH3 := by
  have hBridge1 : q11EdgeS003G015082F00AtanDown = N3.frac (105313905477) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105313905477 : Int) * (105313905477 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11091018686818490597529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G015082F00AtanDown * q11EdgeS003G015082F00AtanDown) = N3.frac (11091018686818490597529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F00AtanDown ^ 2) = (q11EdgeS003G015082F00AtanDown * q11EdgeS003G015082F00AtanDown) := pow_two q11EdgeS003G015082F00AtanDown
  have hBridge8 : (q11EdgeS003G015082F00AtanDown ^ 2) = N3.frac (11091018686818490597529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082F00AtanDown ^ 2)) = N3.frac (-11091018686818490597529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11091018686818490597529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082F00AtanH3 = N3.frac (1451151302198380980536745332399477334980256238501) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_934418aeb1a2b7e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082F00AtanH4 = N3.frac (1199851349779959500580925) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d0d2bd1dea7998e7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-11091018686818490597529 : Int) * (1199851349779959500580925 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (-1478619304645991095277071473829383525096614925 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082F00AtanDown ^ 2)) * q11EdgeS003G015082F00AtanH4) = N3.frac (-1478619304645991095277071473829383525096614925) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 160 : Nat) : Int) + (-1478619304645991095277071473829383525096614925 : Int) * 7) * (((7 * 2 ^ 160 : Nat) : Int) : Int) = (1451151302198380980536745332399477334980256238501 : Int) * 7 * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G015082F00AtanDown ^ 2)) * q11EdgeS003G015082F00AtanH4)) = N3.frac (1451151302198380980536745332399477334980256238501) (((7 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (1451151302198380980536745332399477334980256238501 : Int) * ((7 * 2 ^ 160 : Nat) : Int) = (1451151302198380980536745332399477334980256238501 : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G015082F00AtanDown ^ 2)) * q11EdgeS003G015082F00AtanH4)) = q11EdgeS003G015082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082F00AtanDown ^ 2) 3 2 q11EdgeS003G015082F00AtanH4 q11EdgeS003G015082F00AtanH3 q11EdgeS003G015082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_dd1a0ee8818d66c2 : q11EdgeS003G015082F00AtanH2 = N3.frac (12287455722398274156930475584743820641066607011581742976592472341922018287) (((35 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G015082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F00AtanH2_exact : hsum (-q11EdgeS003G015082F00AtanDown ^ 2) 2 4 = q11EdgeS003G015082F00AtanH2 := by
  have hBridge1 : q11EdgeS003G015082F00AtanDown = N3.frac (105313905477) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105313905477 : Int) * (105313905477 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11091018686818490597529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G015082F00AtanDown * q11EdgeS003G015082F00AtanDown) = N3.frac (11091018686818490597529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F00AtanDown ^ 2) = (q11EdgeS003G015082F00AtanDown * q11EdgeS003G015082F00AtanDown) := pow_two q11EdgeS003G015082F00AtanDown
  have hBridge8 : (q11EdgeS003G015082F00AtanDown ^ 2) = N3.frac (11091018686818490597529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082F00AtanDown ^ 2)) = N3.frac (-11091018686818490597529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11091018686818490597529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082F00AtanH2 = N3.frac (12287455722398274156930475584743820641066607011581742976592472341922018287) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_dd1a0ee8818d66c2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082F00AtanH3 = N3.frac (1451151302198380980536745332399477334980256238501) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_934418aeb1a2b7e9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-11091018686818490597529 : Int) * (1451151302198380980536745332399477334980256238501 : Int) * (((7 * 2 ^ 240 : Nat) : Int) : Int) = (-16094746210083230030521384091321793945156053309517946051754213425264029 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082F00AtanDown ^ 2)) * q11EdgeS003G015082F00AtanH3) = N3.frac (-16094746210083230030521384091321793945156053309517946051754213425264029) (((7 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 240 : Nat) : Int) + (-16094746210083230030521384091321793945156053309517946051754213425264029 : Int) * 5) * (((35 * 2 ^ 240 : Nat) : Int) : Int) = (12287455722398274156930475584743820641066607011581742976592472341922018287 : Int) * 5 * ((7 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G015082F00AtanDown ^ 2)) * q11EdgeS003G015082F00AtanH3)) = N3.frac (12287455722398274156930475584743820641066607011581742976592472341922018287) (((35 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (12287455722398274156930475584743820641066607011581742976592472341922018287 : Int) * ((35 * 2 ^ 240 : Nat) : Int) = (12287455722398274156930475584743820641066607011581742976592472341922018287 : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G015082F00AtanDown ^ 2)) * q11EdgeS003G015082F00AtanH3)) = q11EdgeS003G015082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082F00AtanDown ^ 2) 2 3 q11EdgeS003G015082F00AtanH3 q11EdgeS003G015082F00AtanH2 q11EdgeS003G015082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a55b9485d35b70a1 : q11EdgeS003G015082F00AtanH1 = N3.frac (74350705054140130720670748631303669386301750224175940725810552674227089129152177641925528157741691) (((105 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G015082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F00AtanH1_exact : hsum (-q11EdgeS003G015082F00AtanDown ^ 2) 1 5 = q11EdgeS003G015082F00AtanH1 := by
  have hBridge1 : q11EdgeS003G015082F00AtanDown = N3.frac (105313905477) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105313905477 : Int) * (105313905477 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11091018686818490597529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G015082F00AtanDown * q11EdgeS003G015082F00AtanDown) = N3.frac (11091018686818490597529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F00AtanDown ^ 2) = (q11EdgeS003G015082F00AtanDown * q11EdgeS003G015082F00AtanDown) := pow_two q11EdgeS003G015082F00AtanDown
  have hBridge8 : (q11EdgeS003G015082F00AtanDown ^ 2) = N3.frac (11091018686818490597529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082F00AtanDown ^ 2)) = N3.frac (-11091018686818490597529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11091018686818490597529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082F00AtanH1 = N3.frac (74350705054140130720670748631303669386301750224175940725810552674227089129152177641925528157741691) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a55b9485d35b70a1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082F00AtanH2 = N3.frac (12287455722398274156930475584743820641066607011581742976592472341922018287) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_dd1a0ee8818d66c2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-11091018686818490597529 : Int) * (12287455722398274156930475584743820641066607011581742976592472341922018287 : Int) * (((35 * 2 ^ 320 : Nat) : Int) : Int) = (-136280401030574054385003694876884874930969352768968740778634533183533757723413869626048295012823 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082F00AtanDown ^ 2)) * q11EdgeS003G015082F00AtanH2) = N3.frac (-136280401030574054385003694876884874930969352768968740778634533183533757723413869626048295012823) (((35 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 320 : Nat) : Int) + (-136280401030574054385003694876884874930969352768968740778634533183533757723413869626048295012823 : Int) * 3) * (((105 * 2 ^ 320 : Nat) : Int) : Int) = (74350705054140130720670748631303669386301750224175940725810552674227089129152177641925528157741691 : Int) * 3 * ((35 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G015082F00AtanDown ^ 2)) * q11EdgeS003G015082F00AtanH2)) = N3.frac (74350705054140130720670748631303669386301750224175940725810552674227089129152177641925528157741691) (((105 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (74350705054140130720670748631303669386301750224175940725810552674227089129152177641925528157741691 : Int) * ((105 * 2 ^ 320 : Nat) : Int) = (74350705054140130720670748631303669386301750224175940725810552674227089129152177641925528157741691 : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G015082F00AtanDown ^ 2)) * q11EdgeS003G015082F00AtanH2)) = q11EdgeS003G015082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082F00AtanDown ^ 2) 1 4 q11EdgeS003G015082F00AtanH2 q11EdgeS003G015082F00AtanH1 q11EdgeS003G015082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8927c647f238cdd0 : q11EdgeS003G015082F00AtanH0 = N3.frac (90103870713330601243126535181634662970825453961209128138469718306378622010139443102496338846155076290194548706634887307647) (((35 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G015082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F00AtanH0_exact : hsum (-q11EdgeS003G015082F00AtanDown ^ 2) 0 6 = q11EdgeS003G015082F00AtanH0 := by
  have hBridge1 : q11EdgeS003G015082F00AtanDown = N3.frac (105313905477) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105313905477 : Int) * (105313905477 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11091018686818490597529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G015082F00AtanDown * q11EdgeS003G015082F00AtanDown) = N3.frac (11091018686818490597529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082F00AtanDown ^ 2) = (q11EdgeS003G015082F00AtanDown * q11EdgeS003G015082F00AtanDown) := pow_two q11EdgeS003G015082F00AtanDown
  have hBridge8 : (q11EdgeS003G015082F00AtanDown ^ 2) = N3.frac (11091018686818490597529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082F00AtanDown ^ 2)) = N3.frac (-11091018686818490597529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11091018686818490597529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082F00AtanH0 = N3.frac (90103870713330601243126535181634662970825453961209128138469718306378622010139443102496338846155076290194548706634887307647) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8927c647f238cdd0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082F00AtanH1 = N3.frac (74350705054140130720670748631303669386301750224175940725810552674227089129152177641925528157741691) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a55b9485d35b70a1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-11091018686818490597529 : Int) * (74350705054140130720670748631303669386301750224175940725810552674227089129152177641925528157741691 : Int) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (-274875019711199394830635838470752630714248787813694810603359172544044760449998709541248518649747810062062312411274960513 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082F00AtanDown ^ 2)) * q11EdgeS003G015082F00AtanH1) = N3.frac (-274875019711199394830635838470752630714248787813694810603359172544044760449998709541248518649747810062062312411274960513) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 400 : Nat) : Int) + (-274875019711199394830635838470752630714248787813694810603359172544044760449998709541248518649747810062062312411274960513 : Int) * 1) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (90103870713330601243126535181634662970825453961209128138469718306378622010139443102496338846155076290194548706634887307647 : Int) * 1 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G015082F00AtanDown ^ 2)) * q11EdgeS003G015082F00AtanH1)) = N3.frac (90103870713330601243126535181634662970825453961209128138469718306378622010139443102496338846155076290194548706634887307647) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (90103870713330601243126535181634662970825453961209128138469718306378622010139443102496338846155076290194548706634887307647 : Int) * ((35 * 2 ^ 400 : Nat) : Int) = (90103870713330601243126535181634662970825453961209128138469718306378622010139443102496338846155076290194548706634887307647 : Int) * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G015082F00AtanDown ^ 2)) * q11EdgeS003G015082F00AtanH1)) = q11EdgeS003G015082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082F00AtanDown ^ 2) 0 5 q11EdgeS003G015082F00AtanH1 q11EdgeS003G015082F00AtanH0 q11EdgeS003G015082F00AtanH1_exact hBridge33
theorem q11EdgeS003G015082F00AtanP0_exact : (q11EdgeS003G015082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G015082F00AtanP0 := by
  have hBridge1 : q11EdgeS003G015082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G015082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fd0b2f4bc8035855 : q11EdgeS003G015082F00AtanP1 = N3.frac (11091018686818490597529) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G015082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F00AtanP1_exact : (q11EdgeS003G015082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G015082F00AtanP1 := by
  have hBridge1 : q11EdgeS003G015082F00AtanP1 = N3.frac (11091018686818490597529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fd0b2f4bc8035855
  have hBridge2 : q11EdgeS003G015082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G015082F00AtanDown = N3.frac (105313905477) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (105313905477 : Int) * (105313905477 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11091018686818490597529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G015082F00AtanDown * q11EdgeS003G015082F00AtanDown) = N3.frac (11091018686818490597529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082F00AtanDown ^ 2) = (q11EdgeS003G015082F00AtanDown * q11EdgeS003G015082F00AtanDown) := pow_two q11EdgeS003G015082F00AtanDown
  have hBridge10 : (q11EdgeS003G015082F00AtanDown ^ 2) = N3.frac (11091018686818490597529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11091018686818490597529 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11091018686818490597529 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082F00AtanP0 * (q11EdgeS003G015082F00AtanDown ^ 2)) = N3.frac (11091018686818490597529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11091018686818490597529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (11091018686818490597529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082F00AtanP0 * (q11EdgeS003G015082F00AtanDown ^ 2)) = q11EdgeS003G015082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082F00AtanDown ^ 2) 0 q11EdgeS003G015082F00AtanP0 q11EdgeS003G015082F00AtanP1 q11EdgeS003G015082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_16d9fc7a322a9a7a : q11EdgeS003G015082F00AtanP2 = N3.frac (123010695511356955619688815712031379460905841) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G015082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F00AtanP2_exact : (q11EdgeS003G015082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G015082F00AtanP2 := by
  have hBridge1 : q11EdgeS003G015082F00AtanP2 = N3.frac (123010695511356955619688815712031379460905841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_16d9fc7a322a9a7a
  have hBridge2 : q11EdgeS003G015082F00AtanP1 = N3.frac (11091018686818490597529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fd0b2f4bc8035855
  have hBridge3 : q11EdgeS003G015082F00AtanDown = N3.frac (105313905477) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (105313905477 : Int) * (105313905477 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11091018686818490597529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G015082F00AtanDown * q11EdgeS003G015082F00AtanDown) = N3.frac (11091018686818490597529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082F00AtanDown ^ 2) = (q11EdgeS003G015082F00AtanDown * q11EdgeS003G015082F00AtanDown) := pow_two q11EdgeS003G015082F00AtanDown
  have hBridge10 : (q11EdgeS003G015082F00AtanDown ^ 2) = N3.frac (11091018686818490597529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11091018686818490597529 : Int) * (11091018686818490597529 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (123010695511356955619688815712031379460905841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082F00AtanP1 * (q11EdgeS003G015082F00AtanDown ^ 2)) = N3.frac (123010695511356955619688815712031379460905841) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (123010695511356955619688815712031379460905841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (123010695511356955619688815712031379460905841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082F00AtanP1 * (q11EdgeS003G015082F00AtanDown ^ 2)) = q11EdgeS003G015082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082F00AtanDown ^ 2) 1 q11EdgeS003G015082F00AtanP1 q11EdgeS003G015082F00AtanP2 q11EdgeS003G015082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bed2268e5589eac5 : q11EdgeS003G015082F00AtanP3 = N3.frac (1364313922594999417665589797378119857868442216386899885695696266889) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G015082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F00AtanP3_exact : (q11EdgeS003G015082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G015082F00AtanP3 := by
  have hBridge1 : q11EdgeS003G015082F00AtanP3 = N3.frac (1364313922594999417665589797378119857868442216386899885695696266889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bed2268e5589eac5
  have hBridge2 : q11EdgeS003G015082F00AtanP2 = N3.frac (123010695511356955619688815712031379460905841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_16d9fc7a322a9a7a
  have hBridge3 : q11EdgeS003G015082F00AtanDown = N3.frac (105313905477) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (105313905477 : Int) * (105313905477 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11091018686818490597529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G015082F00AtanDown * q11EdgeS003G015082F00AtanDown) = N3.frac (11091018686818490597529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082F00AtanDown ^ 2) = (q11EdgeS003G015082F00AtanDown * q11EdgeS003G015082F00AtanDown) := pow_two q11EdgeS003G015082F00AtanDown
  have hBridge10 : (q11EdgeS003G015082F00AtanDown ^ 2) = N3.frac (11091018686818490597529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (123010695511356955619688815712031379460905841 : Int) * (11091018686818490597529 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1364313922594999417665589797378119857868442216386899885695696266889 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082F00AtanP2 * (q11EdgeS003G015082F00AtanDown ^ 2)) = N3.frac (1364313922594999417665589797378119857868442216386899885695696266889) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1364313922594999417665589797378119857868442216386899885695696266889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1364313922594999417665589797378119857868442216386899885695696266889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082F00AtanP2 * (q11EdgeS003G015082F00AtanDown ^ 2)) = q11EdgeS003G015082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082F00AtanDown ^ 2) 2 q11EdgeS003G015082F00AtanP2 q11EdgeS003G015082F00AtanP3 q11EdgeS003G015082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3bb97d05379ba488 : q11EdgeS003G015082F00AtanP4 = N3.frac (15131631210187774269210089869564196782724780111675683859825154208737314325203672267917281) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G015082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F00AtanP4_exact : (q11EdgeS003G015082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G015082F00AtanP4 := by
  have hBridge1 : q11EdgeS003G015082F00AtanP4 = N3.frac (15131631210187774269210089869564196782724780111675683859825154208737314325203672267917281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3bb97d05379ba488
  have hBridge2 : q11EdgeS003G015082F00AtanP3 = N3.frac (1364313922594999417665589797378119857868442216386899885695696266889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bed2268e5589eac5
  have hBridge3 : q11EdgeS003G015082F00AtanDown = N3.frac (105313905477) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (105313905477 : Int) * (105313905477 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11091018686818490597529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G015082F00AtanDown * q11EdgeS003G015082F00AtanDown) = N3.frac (11091018686818490597529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082F00AtanDown ^ 2) = (q11EdgeS003G015082F00AtanDown * q11EdgeS003G015082F00AtanDown) := pow_two q11EdgeS003G015082F00AtanDown
  have hBridge10 : (q11EdgeS003G015082F00AtanDown ^ 2) = N3.frac (11091018686818490597529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1364313922594999417665589797378119857868442216386899885695696266889 : Int) * (11091018686818490597529 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (15131631210187774269210089869564196782724780111675683859825154208737314325203672267917281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082F00AtanP3 * (q11EdgeS003G015082F00AtanDown ^ 2)) = N3.frac (15131631210187774269210089869564196782724780111675683859825154208737314325203672267917281) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15131631210187774269210089869564196782724780111675683859825154208737314325203672267917281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (15131631210187774269210089869564196782724780111675683859825154208737314325203672267917281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082F00AtanP3 * (q11EdgeS003G015082F00AtanDown ^ 2)) = q11EdgeS003G015082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082F00AtanDown ^ 2) 3 q11EdgeS003G015082F00AtanP3 q11EdgeS003G015082F00AtanP4 q11EdgeS003G015082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_65ebd55870b73f8a : q11EdgeS003G015082F00AtanP5 = N3.frac (167825204514238495859374157956972146957957007309353521119509955853825089192063383473925207012505467902034998649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G015082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F00AtanP5_exact : (q11EdgeS003G015082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G015082F00AtanP5 := by
  have hBridge1 : q11EdgeS003G015082F00AtanP5 = N3.frac (167825204514238495859374157956972146957957007309353521119509955853825089192063383473925207012505467902034998649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_65ebd55870b73f8a
  have hBridge2 : q11EdgeS003G015082F00AtanP4 = N3.frac (15131631210187774269210089869564196782724780111675683859825154208737314325203672267917281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3bb97d05379ba488
  have hBridge3 : q11EdgeS003G015082F00AtanDown = N3.frac (105313905477) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (105313905477 : Int) * (105313905477 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11091018686818490597529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G015082F00AtanDown * q11EdgeS003G015082F00AtanDown) = N3.frac (11091018686818490597529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082F00AtanDown ^ 2) = (q11EdgeS003G015082F00AtanDown * q11EdgeS003G015082F00AtanDown) := pow_two q11EdgeS003G015082F00AtanDown
  have hBridge10 : (q11EdgeS003G015082F00AtanDown ^ 2) = N3.frac (11091018686818490597529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15131631210187774269210089869564196782724780111675683859825154208737314325203672267917281 : Int) * (11091018686818490597529 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (167825204514238495859374157956972146957957007309353521119509955853825089192063383473925207012505467902034998649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082F00AtanP4 * (q11EdgeS003G015082F00AtanDown ^ 2)) = N3.frac (167825204514238495859374157956972146957957007309353521119509955853825089192063383473925207012505467902034998649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (167825204514238495859374157956972146957957007309353521119509955853825089192063383473925207012505467902034998649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (167825204514238495859374157956972146957957007309353521119509955853825089192063383473925207012505467902034998649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082F00AtanP4 * (q11EdgeS003G015082F00AtanDown ^ 2)) = q11EdgeS003G015082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082F00AtanDown ^ 2) 4 q11EdgeS003G015082F00AtanP4 q11EdgeS003G015082F00AtanP5 q11EdgeS003G015082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_be87ddabb7fde345 : q11EdgeS003G015082F00AtanP6 = N3.frac (1861352479386554062560138108830647012794422586887906715870105943589616973591253337638751743326130886657364008840560111293290717738321) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G015082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F00AtanP6_exact : (q11EdgeS003G015082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G015082F00AtanP6 := by
  have hBridge1 : q11EdgeS003G015082F00AtanP6 = N3.frac (1861352479386554062560138108830647012794422586887906715870105943589616973591253337638751743326130886657364008840560111293290717738321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_be87ddabb7fde345
  have hBridge2 : q11EdgeS003G015082F00AtanP5 = N3.frac (167825204514238495859374157956972146957957007309353521119509955853825089192063383473925207012505467902034998649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_65ebd55870b73f8a
  have hBridge3 : q11EdgeS003G015082F00AtanDown = N3.frac (105313905477) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (105313905477 : Int) * (105313905477 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11091018686818490597529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G015082F00AtanDown * q11EdgeS003G015082F00AtanDown) = N3.frac (11091018686818490597529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082F00AtanDown ^ 2) = (q11EdgeS003G015082F00AtanDown * q11EdgeS003G015082F00AtanDown) := pow_two q11EdgeS003G015082F00AtanDown
  have hBridge10 : (q11EdgeS003G015082F00AtanDown ^ 2) = N3.frac (11091018686818490597529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (167825204514238495859374157956972146957957007309353521119509955853825089192063383473925207012505467902034998649 : Int) * (11091018686818490597529 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1861352479386554062560138108830647012794422586887906715870105943589616973591253337638751743326130886657364008840560111293290717738321 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082F00AtanP5 * (q11EdgeS003G015082F00AtanDown ^ 2)) = N3.frac (1861352479386554062560138108830647012794422586887906715870105943589616973591253337638751743326130886657364008840560111293290717738321) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1861352479386554062560138108830647012794422586887906715870105943589616973591253337638751743326130886657364008840560111293290717738321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1861352479386554062560138108830647012794422586887906715870105943589616973591253337638751743326130886657364008840560111293290717738321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082F00AtanP5 * (q11EdgeS003G015082F00AtanDown ^ 2)) = q11EdgeS003G015082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082F00AtanDown ^ 2) 5 q11EdgeS003G015082F00AtanP5 q11EdgeS003G015082F00AtanP6 q11EdgeS003G015082F00AtanP5_exact hBridge19
def q11EdgeS003G015082F00AtanSeries : QI := ⟨((149132456602986490933139475607149202343070470441199117886803945957305829227209584758584693686473543103666512405781260503665014918503642651834526696381163870177 : Rat) / (455 * 2 ^ 520)), ((149132456604420608364468396732612073693685863051210162937812889308869613292159850996870166727774665759283225450623691225685166089715784956089655117946553788447 : Rat) / (455 * 2 ^ 520))⟩
def q11EdgeS003G015082F00AtanShifted : QI := ⟨((149132456602986490933139475607149202343070470441199117886803945957305829227209584758584693686473543103666512405781260503665014918503642651834526696381163870177 : Rat) / (455 * 2 ^ 520)), ((149132456604420608364468396732612073693685863051210162937812889308869613292159850996870166727774665759283225450623691225685166089715784956089655117946553788447 : Rat) / (455 * 2 ^ 520))⟩
def q11EdgeS003G015082F00AtanPositive : QI := ⟨((43946176609614266301232344548928094194982021790503498442061051719001340448926665942291696990832681151988462404841317577920812289963766099194443171219059455109747574918062493 : Rat) / (8678436279296875 * 2 ^ 520)), ((43946176609641619920600661742223791214585890365961379031272571456349454347549874339644087822063149070668770263043199659492521459836430584749564682352540816510481579075722851 : Rat) / (8678436279296875 * 2 ^ 520))⟩
def q11EdgeS003G015082F00AtanValue : QI := ⟨((405528804759 : Rat) / 274877906944), ((811057609519 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_73d743e5db27b16b : q11EdgeS003G015082F00AtanSeries.lo = N3.frac (149132456602986490933139475607149202343070470441199117886803945957305829227209584758584693686473543103666512405781260503665014918503642651834526696381163870177) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G015082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a1b4f5449b42750b : q11EdgeS003G015082F00AtanSeries.hi = N3.frac (149132456604420608364468396732612073693685863051210162937812889308869613292159850996870166727774665759283225450623691225685166089715784956089655117946553788447) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G015082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F00AtanSeries_exact : atser q11EdgeS003G015082F00AtanRatio = q11EdgeS003G015082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G015082F00AtanRatio q11EdgeS003G015082F00AtanDown q11EdgeS003G015082F00AtanUp q11EdgeS003G015082F00AtanH0 q11EdgeS003G015082F00AtanP6 q11EdgeS003G015082F00AtanSeries
    q11EdgeS003G015082F00AtanDown_exact q11EdgeS003G015082F00AtanUp_exact q11EdgeS003G015082F00AtanH0_exact q11EdgeS003G015082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082F00AtanDown = N3.frac (105313905477) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G015082F00AtanUp = N3.frac (52656952739) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G015082F00AtanH0 = N3.frac (90103870713330601243126535181634662970825453961209128138469718306378622010139443102496338846155076290194548706634887307647) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8927c647f238cdd0
  have hBridge7 : q11EdgeS003G015082F00AtanP6 = N3.frac (1861352479386554062560138108830647012794422586887906715870105943589616973591253337638751743326130886657364008840560111293290717738321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_be87ddabb7fde345
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (105313905477 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 105313905477 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G015082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (105313905477 : Int) * (90103870713330601243126535181634662970825453961209128138469718306378622010139443102496338846155076290194548706634887307647 : Int) * (((35 * 2 ^ 440 : Nat) : Int) : Int) = (9489190523415527503170206622069187922456263867136393345404380881144774724549337046485719051982538949309272524431219124668083177282619 : Int) * 1099511627776 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G015082F00AtanDown * q11EdgeS003G015082F00AtanH0) = N3.frac (9489190523415527503170206622069187922456263867136393345404380881144774724549337046485719051982538949309272524431219124668083177282619) (((35 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (105313905477 : Int) * (1861352479386554062560138108830647012794422586887906715870105943589616973591253337638751743326130886657364008840560111293290717738321 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (196026299073495145489208729421456298506184229948306827469537833153172816035424059234048267468917113781563833713016539924478218872175025014684117 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G015082F00AtanDown * q11EdgeS003G015082F00AtanP6) = N3.frac (196026299073495145489208729421456298506184229948306827469537833153172816035424059234048267468917113781563833713016539924478218872175025014684117) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (196026299073495145489208729421456298506184229948306827469537833153172816035424059234048267468917113781563833713016539924478218872175025014684117 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (196026299073495145489208729421456298506184229948306827469537833153172816035424059234048267468917113781563833713016539924478218872175025014684117 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G015082F00AtanDown * q11EdgeS003G015082F00AtanP6) / (13 : Rat)) = N3.frac (196026299073495145489208729421456298506184229948306827469537833153172816035424059234048267468917113781563833713016539924478218872175025014684117) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : ((9489190523415527503170206622069187922456263867136393345404380881144774724549337046485719051982538949309272524431219124668083177282619 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (196026299073495145489208729421456298506184229948306827469537833153172816035424059234048267468917113781563833713016539924478218872175025014684117 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (149132456602986490933139475607149202343070470441199117886803945957305829227209584758584693686473543103666512405781260503665014918503642651834526696381163870177 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G015082F00AtanDown * q11EdgeS003G015082F00AtanH0) - ((q11EdgeS003G015082F00AtanDown * q11EdgeS003G015082F00AtanP6) / (13 : Rat))) = N3.frac (149132456602986490933139475607149202343070470441199117886803945957305829227209584758584693686473543103666512405781260503665014918503642651834526696381163870177) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt37 : ((9489190523415527503170206622069187922456263867136393345404380881144774724549337046485719051982538949309272524431219124668083177282619 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (196026299073495145489208729421456298506184229948306827469537833153172816035424059234048267468917113781563833713016539924478218872175025014684117 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (149132456603000212774074620267333446954129972382094550782900327435228696875530306855707173370619926482389336603745969972024926076298356127155578948132191758367 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G015082F00AtanDown * q11EdgeS003G015082F00AtanH0) + ((q11EdgeS003G015082F00AtanDown * q11EdgeS003G015082F00AtanP6) / (13 : Rat))) = N3.frac (149132456603000212774074620267333446954129972382094550782900327435228696875530306855707173370619926482389336603745969972024926076298356127155578948132191758367) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((52656952739 : Int) * 1099511627776 - (105313905477 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G015082F00AtanUp - q11EdgeS003G015082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt47 : ((149132456603000212774074620267333446954129972382094550782900327435228696875530306855707173370619926482389336603745969972024926076298356127155578948132191758367 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 520 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (149132456604420608364468396732612073693685863051210162937812889308869613292159850996870166727774665759283225450623691225685166089715784956089655117946553788447 : Int) * ((455 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G015082F00AtanDown * q11EdgeS003G015082F00AtanH0) + ((q11EdgeS003G015082F00AtanDown * q11EdgeS003G015082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G015082F00AtanUp - q11EdgeS003G015082F00AtanDown)) = N3.frac (149132456604420608364468396732612073693685863051210162937812889308869613292159850996870166727774665759283225450623691225685166089715784956089655117946553788447) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G015082F00AtanSeries.lo = N3.frac (149132456602986490933139475607149202343070470441199117886803945957305829227209584758584693686473543103666512405781260503665014918503642651834526696381163870177) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73d743e5db27b16b
  have hBridge52 : q11EdgeS003G015082F00AtanSeries.hi = N3.frac (149132456604420608364468396732612073693685863051210162937812889308869613292159850996870166727774665759283225450623691225685166089715784956089655117946553788447) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a1b4f5449b42750b
  have hInt53 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt54 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (149132456602986490933139475607149202343070470441199117886803945957305829227209584758584693686473543103666512405781260503665014918503642651834526696381163870177 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (149132456602986490933139475607149202343070470441199117886803945957305829227209584758584693686473543103666512405781260503665014918503642651834526696381163870177 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G015082F00AtanDown * q11EdgeS003G015082F00AtanH0) - ((q11EdgeS003G015082F00AtanDown * q11EdgeS003G015082F00AtanP6) / (13 : Rat))) = q11EdgeS003G015082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt58 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (149132456604420608364468396732612073693685863051210162937812889308869613292159850996870166727774665759283225450623691225685166089715784956089655117946553788447 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (149132456604420608364468396732612073693685863051210162937812889308869613292159850996870166727774665759283225450623691225685166089715784956089655117946553788447 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G015082F00AtanDown * q11EdgeS003G015082F00AtanH0) + ((q11EdgeS003G015082F00AtanDown * q11EdgeS003G015082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G015082F00AtanUp - q11EdgeS003G015082F00AtanDown)) = q11EdgeS003G015082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f63e706fa806fab6 : q11EdgeS003G015082F00AtanShifted.lo = N3.frac (149132456602986490933139475607149202343070470441199117886803945957305829227209584758584693686473543103666512405781260503665014918503642651834526696381163870177) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G015082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ee1c749635b2feac : q11EdgeS003G015082F00AtanShifted.hi = N3.frac (149132456604420608364468396732612073693685863051210162937812889308869613292159850996870166727774665759283225450623691225685166089715784956089655117946553788447) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G015082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F00AtanShifted_exact : atanS q11EdgeS003G015082F00AtanReduced = q11EdgeS003G015082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G015082F00AtanReduced q11EdgeS003G015082F00AtanRatio q11EdgeS003G015082F00AtanIndex q11EdgeS003G015082F00AtanSeries q11EdgeS003G015082F00AtanShifted
    q11EdgeS003G015082F00AtanIndex_exact q11EdgeS003G015082F00AtanRatio_exact q11EdgeS003G015082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082F00AtanSeries.lo = N3.frac (149132456602986490933139475607149202343070470441199117886803945957305829227209584758584693686473543103666512405781260503665014918503642651834526696381163870177) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73d743e5db27b16b
  have hBridge5 : q11EdgeS003G015082F00AtanSeries.hi = N3.frac (149132456604420608364468396732612073693685863051210162937812889308869613292159850996870166727774665759283225450623691225685166089715784956089655117946553788447) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a1b4f5449b42750b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt8 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt9 : ((0 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (149132456602986490933139475607149202343070470441199117886803945957305829227209584758584693686473543103666512405781260503665014918503642651834526696381163870177 : Int) * 1) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (149132456602986490933139475607149202343070470441199117886803945957305829227209584758584693686473543103666512405781260503665014918503642651834526696381163870177 : Int) * 1 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G015082F00AtanSeries.lo) = N3.frac (149132456602986490933139475607149202343070470441199117886803945957305829227209584758584693686473543103666512405781260503665014918503642651834526696381163870177) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt13 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt14 : ((0 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (149132456604420608364468396732612073693685863051210162937812889308869613292159850996870166727774665759283225450623691225685166089715784956089655117946553788447 : Int) * 1) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (149132456604420608364468396732612073693685863051210162937812889308869613292159850996870166727774665759283225450623691225685166089715784956089655117946553788447 : Int) * 1 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G015082F00AtanSeries.hi) = N3.frac (149132456604420608364468396732612073693685863051210162937812889308869613292159850996870166727774665759283225450623691225685166089715784956089655117946553788447) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G015082F00AtanShifted.lo = N3.frac (149132456602986490933139475607149202343070470441199117886803945957305829227209584758584693686473543103666512405781260503665014918503642651834526696381163870177) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f63e706fa806fab6
  have hBridge17 : q11EdgeS003G015082F00AtanShifted.hi = N3.frac (149132456604420608364468396732612073693685863051210162937812889308869613292159850996870166727774665759283225450623691225685166089715784956089655117946553788447) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ee1c749635b2feac
  have hInt18 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt19 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt20 : (149132456602986490933139475607149202343070470441199117886803945957305829227209584758584693686473543103666512405781260503665014918503642651834526696381163870177 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (149132456602986490933139475607149202343070470441199117886803945957305829227209584758584693686473543103666512405781260503665014918503642651834526696381163870177 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G015082F00AtanSeries.lo) = q11EdgeS003G015082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt23 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt24 : (149132456604420608364468396732612073693685863051210162937812889308869613292159850996870166727774665759283225450623691225685166089715784956089655117946553788447 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (149132456604420608364468396732612073693685863051210162937812889308869613292159850996870166727774665759283225450623691225685166089715784956089655117946553788447 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G015082F00AtanSeries.hi) = q11EdgeS003G015082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G015082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_29afb15a37c84e87 : q11EdgeS003G015082F00AtanPositive.lo = N3.frac (43946176609614266301232344548928094194982021790503498442061051719001340448926665942291696990832681151988462404841317577920812289963766099194443171219059455109747574918062493) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G015082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_145256a66cfacbea : q11EdgeS003G015082F00AtanPositive.hi = N3.frac (43946176609641619920600661742223791214585890365961379031272571456349454347549874339644087822063149070668770263043199659492521459836430584749564682352540816510481579075722851) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G015082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082F00AtanPositive_exact : atanP q11EdgeS003G015082F00AtanMagnitude = q11EdgeS003G015082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G015082F00AtanMagnitude q11EdgeS003G015082F00AtanReduced q11EdgeS003G015082F00AtanShifted q11EdgeS003G015082F00AtanPositive
    q11EdgeS003G015082F00AtanReduced_exact q11EdgeS003G015082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082F00AtanMagnitude = N3.frac (14557938831055725144381) (1394394888850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1394394888850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1394394888849999999999 rfl
  have hInt7 : (1 : Int) * 1394394888850000000000 < (14557938831055725144381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13163543942205725144380 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G015082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G015082F00AtanShifted.lo = N3.frac (149132456602986490933139475607149202343070470441199117886803945957305829227209584758584693686473543103666512405781260503665014918503642651834526696381163870177) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f63e706fa806fab6
  have hBridge24 : q11EdgeS003G015082F00AtanShifted.hi = N3.frac (149132456604420608364468396732612073693685863051210162937812889308869613292159850996870166727774665759283225450623691225685166089715784956089655117946553788447) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ee1c749635b2feac
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt33 : ((157079632679489661923 : Int) * ((455 * 2 ^ 520 : Nat) : Int) - (149132456604420608364468396732612073693685863051210162937812889308869613292159850996870166727774665759283225450623691225685166089715784956089655117946553788447 : Int) * 100000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (43946176609614266301232344548928094194982021790503498442061051719001340448926665942291696990832681151988462404841317577920812289963766099194443171219059455109747574918062493 : Int) * 100000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G015082F00AtanShifted.hi) = N3.frac (43946176609614266301232344548928094194982021790503498442061051719001340448926665942291696990832681151988462404841317577920812289963766099194443171219059455109747574918062493) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt42 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt43 : ((314159265358979323847 : Int) * ((455 * 2 ^ 520 : Nat) : Int) - (149132456602986490933139475607149202343070470441199117886803945957305829227209584758584693686473543103666512405781260503665014918503642651834526696381163870177 : Int) * 200000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (43946176609641619920600661742223791214585890365961379031272571456349454347549874339644087822063149070668770263043199659492521459836430584749564682352540816510481579075722851 : Int) * 200000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G015082F00AtanShifted.lo) = N3.frac (43946176609641619920600661742223791214585890365961379031272571456349454347549874339644087822063149070668770263043199659492521459836430584749564682352540816510481579075722851) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G015082F00AtanPositive.lo = N3.frac (43946176609614266301232344548928094194982021790503498442061051719001340448926665942291696990832681151988462404841317577920812289963766099194443171219059455109747574918062493) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_29afb15a37c84e87
  have hBridge46 : q11EdgeS003G015082F00AtanPositive.hi = N3.frac (43946176609641619920600661742223791214585890365961379031272571456349454347549874339644087822063149070668770263043199659492521459836430584749564682352540816510481579075722851) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_145256a66cfacbea
  have hInt47 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt48 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt49 : (43946176609614266301232344548928094194982021790503498442061051719001340448926665942291696990832681151988462404841317577920812289963766099194443171219059455109747574918062493 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (43946176609614266301232344548928094194982021790503498442061051719001340448926665942291696990832681151988462404841317577920812289963766099194443171219059455109747574918062493 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G015082F00AtanShifted.hi) = q11EdgeS003G015082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt52 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt53 : (43946176609641619920600661742223791214585890365961379031272571456349454347549874339644087822063149070668770263043199659492521459836430584749564682352540816510481579075722851 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (43946176609641619920600661742223791214585890365961379031272571456349454347549874339644087822063149070668770263043199659492521459836430584749564682352540816510481579075722851 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G015082F00AtanShifted.lo) = q11EdgeS003G015082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G015082F00AtanValue_exact : atanI q11EdgeS003G015082F00AtanArgument = q11EdgeS003G015082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G015082F00AtanArgument q11EdgeS003G015082F00AtanMagnitude q11EdgeS003G015082F00AtanPositive q11EdgeS003G015082F00AtanValue
    q11EdgeS003G015082F00AtanMagnitude_exact q11EdgeS003G015082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082F00AtanArgument = N3.frac (14557938831055725144381) (1394394888850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1394394888850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1394394888849999999999 rfl
  have hInt7 : (0 : Int) * 1394394888850000000000 ≤ (14557938831055725144381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14557938831055725144381 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G015082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G015082F00AtanPositive.lo = N3.frac (43946176609614266301232344548928094194982021790503498442061051719001340448926665942291696990832681151988462404841317577920812289963766099194443171219059455109747574918062493) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_29afb15a37c84e87
  have hBridge10 : q11EdgeS003G015082F00AtanPositive.hi = N3.frac (43946176609641619920600661742223791214585890365961379031272571456349454347549874339644087822063149070668770263043199659492521459836430584749564682352540816510481579075722851) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_145256a66cfacbea
  have hInt11 : 0 < ((8678436279296875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt12 : (1622115219036 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) ≤ (43946176609614266301232344548928094194982021790503498442061051719001340448926665942291696990832681151988462404841317577920812289963766099194443171219059455109747574918062493 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 16257050736357717738282482838192531213869164112228497854326389441757918773904268250646325461892132059201665821060149106963580635606181549472560073732179222627401502522605568 rfl
  have hInt13 : (43946176609614266301232344548928094194982021790503498442061051719001340448926665942291696990832681151988462404841317577920812289963766099194443171219059455109747574918062493 : Int) * 1099511627776 < ((1622115219036 : Int)+1) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13530803795497173278837543402938621071302278506763391729971562007916898773378270198791432378273595770871403004500647539220296398961375527312729527331142377372598497477394431 rfl
  have hBridge14 : (rdn q11EdgeS003G015082F00AtanPositive.lo) = N3.frac (1622115219036) 1099511627776 := root129_rdn_cert (1622115219036 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((8678436279296875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt16 : ((1622115219038 : Int)-1) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) < (43946176609641619920600661742223791214585890365961379031272571456349454347549874339644087822063149070668770263043199659492521459836430584749564682352540816510481579075722851 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 16544818761726384803601920718222699037166292664228659052405132230736411491221181332758045896058495157484156931216514297938730760055916152534268960146437975210893466849509375 rfl
  have hInt17 : (43946176609641619920600661742223791214585890365961379031272571456349454347549874339644087822063149070668770263043199659492521459836430584749564682352540816510481579075722851 : Int) * 1099511627776 ≤ (1622115219038 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13243035770128506213518105522908453248005149954763230531892819218938406056061357116679711944107232672588911894344282348245146274511640924251020640916883624789106533150490624 rfl
  have hBridge18 : (rup q11EdgeS003G015082F00AtanPositive.hi) = N3.frac (1622115219038) 1099511627776 := root129_rup_cert (1622115219038 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G015082F00AtanValue.lo = N3.frac (405528804759) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G015082F00AtanValue.hi = N3.frac (811057609519) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1622115219036 : Int) * 274877906944 = (405528804759 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G015082F00AtanPositive.lo) = q11EdgeS003G015082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1622115219038 : Int) * 549755813888 = (811057609519 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G015082F00AtanPositive.hi) = q11EdgeS003G015082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G015082F00 : EV := ⟨⟨((39402449867 : Rat) / 68719476736), ((157609799469 : Rat) / 274877906944)⟩, ⟨((2327760707847 : Rat) / 2199023255552), ((2327760707849 : Rat) / 2199023255552)⟩, ⟨((405528804759 : Rat) / 274877906944), ((811057609519 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G015082F00AtU_exact : edge q11EdgeS003G015082F00U q11EdgeS003G015082Y = q11EdgeS003G015082F00 := by
  refine q11Edge082_exact q11EdgeS003G015082F00U q11EdgeS003G015082Y q11EdgeS003G015082F00LogArgument q11EdgeS003G015082F00AtanArgument q11EdgeS003G015082F00LogValue q11EdgeS003G015082F00AtanValue q11EdgeS003G015082F00
    q11EdgeS003G015082F00LogArgument_exact q11EdgeS003G015082F00AtanArgument_exact q11EdgeS003G015082F00LogValue_exact q11EdgeS003G015082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082F00U = N3.frac (14557938831055725144381) (5074153319198756845000) := rfl
  have hBridge5 : q11EdgeS003G015082Y = N3.frac (278878977770000000) (1014830663839751369) := rfl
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
  have hInt17 : 0 < (5074153319198756845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5074153319198756844999 rfl
  have hInt18 : (0 : Int) * 5074153319198756845000 ≤ (14557938831055725144381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14557938831055725144381 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G015082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1014830663839751369 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1014830663839751368 rfl
  have hInt22 : (0 : Int) * 1014830663839751369 ≤ (278878977770000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 278878977770000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G015082F00LogValue.lo = N3.frac (2327760707847) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G015082F00LogValue.hi = N3.frac (2327760707849) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2327760707847 : Int) * (2199023255552 : Int) = (2327760707847 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F00LogValue.lo) = N3.frac (2327760707847) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2327760707849 : Int) * (2199023255552 : Int) = (2327760707849 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F00LogValue.hi) = N3.frac (2327760707849) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G015082F00AtanValue.lo = N3.frac (405528804759) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G015082F00AtanValue.hi = N3.frac (811057609519) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2327760707847 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (128737452295 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F00LogValue.lo) - (1 : Rat)) = N3.frac (128737452295) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2231636230230887380288628850688000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14557938831055725144381 : Int) * (128737452295 : Int) * (2231636230230887380288628850688000 : Int) = (374830391155312896052276194960879 : Int) * 5074153319198756845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G015082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F00LogValue.lo) - (1 : Rat))) = N3.frac (374830391155312896052276194960879) (2231636230230887380288628850688000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (167640942775757765947162624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (278878977770000000 : Int) * (405528804759 : Int) * (167640942775757765947162624 : Int) = (67964818826610475485234375 : Int) * 1014830663839751369 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G015082Y * q11EdgeS003G015082F00AtanValue.lo) = N3.frac (67964818826610475485234375) (167640942775757765947162624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2231636230230887380288628850688000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (167640942775757765947162624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2231636230230887380288628850688000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((374830391155312896052276194960879 : Int) * 167640942775757765947162624 + (67964818826610475485234375 : Int) * 2231636230230887380288628850688000) * (2231636230230887380288628850688000 : Int) = (1279578059375151545711716194960879 : Int) * 2231636230230887380288628850688000 * 167640942775757765947162624 := rfl
  have hBridge57 : ((q11EdgeS003G015082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082F00AtanValue.lo)) = N3.frac (1279578059375151545711716194960879) (2231636230230887380288628850688000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2327760707849 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (128737452297 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F00LogValue.hi) - (1 : Rat)) = N3.frac (128737452297) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11158181151154436901443144253440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14557938831055725144381 : Int) * (128737452297 : Int) * (11158181151154436901443144253440000 : Int) = (1874151955805680357923492425093157 : Int) * 5074153319198756845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G015082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F00LogValue.hi) - (1 : Rat))) = N3.frac (1874151955805680357923492425093157) (11158181151154436901443144253440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4358664512169701914626228224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (278878977770000000 : Int) * (811057609519 : Int) * (4358664512169701914626228224 : Int) = (1767085289494051104629921875 : Int) * 1014830663839751369 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G015082Y * q11EdgeS003G015082F00AtanValue.hi) = N3.frac (1767085289494051104629921875) (4358664512169701914626228224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11158181151154436901443144253440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4358664512169701914626228224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11158181151154436901443144253440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1874151955805680357923492425093157 : Int) * 4358664512169701914626228224 + (1767085289494051104629921875 : Int) * 11158181151154436901443144253440000) * (11158181151154436901443144253440000 : Int) = (6397890296910451185776092425093157 : Int) * 11158181151154436901443144253440000 * 4358664512169701914626228224 := rfl
  have hBridge77 : ((q11EdgeS003G015082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082F00AtanValue.hi)) = N3.frac (6397890296910451185776092425093157) (11158181151154436901443144253440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2231636230230887380288628850688000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (630439197872 : Int) * 2231636230230887380288628850688000 ≤ (1279578059375151545711716194960879 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1173496084240949485517062593839104 rfl
  have hInt80 : (1279578059375151545711716194960879 : Int) * 1099511627776 < ((630439197872 : Int)+1) * 2231636230230887380288628850688000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1058140145989937894771566256848895 rfl
  have hBridge81 : (rdn ((q11EdgeS003G015082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082F00AtanValue.lo))) = N3.frac (630439197872) 1099511627776 := root129_rdn_cert (630439197872 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11158181151154436901443144253440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((630439197876 : Int)-1) * 11158181151154436901443144253440000 < (6397890296910451185776092425093157 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10538796586144467122171092068728831 rfl
  have hInt84 : (6397890296910451185776092425093157 : Int) * 1099511627776 ≤ (630439197876 : Int) * 11158181151154436901443144253440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 619384565009969779272052184711168 rfl
  have hBridge85 : (rup ((q11EdgeS003G015082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082F00AtanValue.hi))) = N3.frac (630439197876) 1099511627776 := root129_rup_cert (630439197876 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G015082F00.g.lo = N3.frac (39402449867) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (630439197872 : Int) * 68719476736 = (39402449867 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G015082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082F00AtanValue.lo))) = q11EdgeS003G015082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G015082F00.g.hi = N3.frac (157609799469) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (630439197876 : Int) * 274877906944 = (157609799469 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G015082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082F00AtanValue.hi))) = q11EdgeS003G015082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G015082F00.l.lo = N3.frac (2327760707847) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2327760707847 : Int) * 2199023255552 = (2327760707847 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F00LogValue.lo) = q11EdgeS003G015082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G015082F00.l.hi = N3.frac (2327760707849) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2327760707849 : Int) * 2199023255552 = (2327760707849 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082F00LogValue.hi) = q11EdgeS003G015082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G015082F00.a.lo = N3.frac (405528804759) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (405528804759 : Int) * 274877906944 = (405528804759 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G015082F00AtanValue.lo = q11EdgeS003G015082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G015082F00.a.hi = N3.frac (811057609519) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (811057609519 : Int) * 549755813888 = (811057609519 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G015082F00AtanValue.hi = q11EdgeS003G015082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G015082F00_exact : edge (q11EdgeS003G015082X + frequencyEdge 0) q11EdgeS003G015082Y = q11EdgeS003G015082F00 := by
  rw [q11EdgeS003G015082F00U_exact]
  exact q11EdgeS003G015082F00AtU_exact

end Li2Lean.P0.Q11Data
end
