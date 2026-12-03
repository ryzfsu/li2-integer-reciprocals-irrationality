/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G037.Coordinates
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
def q11EdgeS001G037082F01U : Rat := ((305560979321033376461 : Rat) / 78401692340371445000)
def q11EdgeS001G037082F01LogArgument : Rat := ((93480871638483822234611421939950148884521 : Rat) / 6146825361834258508822600571388025000000)
def q11EdgeS001G037082F01AtanArgument : Rat := ((305560979321033376461 : Rat) / 10647044418750000000)
theorem q11EdgeS001G037082F01U_exact : q11EdgeS001G037082X + frequencyEdge 1 = q11EdgeS001G037082F01U := by
  have hBridge1 : q11EdgeS001G037082X = N3.frac (187958440810476208961) (78401692340371445000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187958440810476208961 : Int) * 2 + (3 : Int) * 78401692340371445000) * (78401692340371445000 : Int) = (305560979321033376461 : Int) * 78401692340371445000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G037082X + frequencyEdge 1) = N3.frac (305560979321033376461) (78401692340371445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G037082F01U = N3.frac (305560979321033376461) (78401692340371445000) := rfl
  have hInt9 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (305560979321033376461 : Int) * 78401692340371445000 = (305560979321033376461 : Int) * 78401692340371445000 := rfl
  have hBridge12 : (q11EdgeS001G037082X + frequencyEdge 1) = q11EdgeS001G037082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G037082F01LogArgument_exact : q11EdgeS001G037082F01U ^ 2 + q11EdgeS001G037082Y ^ 2 = q11EdgeS001G037082F01LogArgument := by
  have hBridge1 : q11EdgeS001G037082F01U = N3.frac (305560979321033376461) (78401692340371445000) := rfl
  have hInt2 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (305560979321033376461 : Int) * (305560979321033376461 : Int) * (6146825361834258508822600571388025000000 : Int) = (93367512083628986709259859439950148884521 : Int) * 78401692340371445000 * 78401692340371445000 := rfl
  have hBridge6 : (q11EdgeS001G037082F01U * q11EdgeS001G037082F01U) = N3.frac (93367512083628986709259859439950148884521) (6146825361834258508822600571388025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F01U ^ 2) = (q11EdgeS001G037082F01U * q11EdgeS001G037082F01U) := pow_two q11EdgeS001G037082F01U
  have hBridge8 : (q11EdgeS001G037082F01U ^ 2) = N3.frac (93367512083628986709259859439950148884521) (6146825361834258508822600571388025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082Y = N3.frac (2129408883750000) (15680338468074289) := rfl
  have hInt10 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (245873014473370340352904022855521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2129408883750000 : Int) * (2129408883750000 : Int) * (245873014473370340352904022855521 : Int) = (4534382194193421014062500000000 : Int) * 15680338468074289 * 15680338468074289 := rfl
  have hBridge14 : (q11EdgeS001G037082Y * q11EdgeS001G037082Y) = N3.frac (4534382194193421014062500000000) (245873014473370340352904022855521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G037082Y ^ 2) = (q11EdgeS001G037082Y * q11EdgeS001G037082Y) := pow_two q11EdgeS001G037082Y
  have hBridge16 : (q11EdgeS001G037082Y ^ 2) = N3.frac (4534382194193421014062500000000) (245873014473370340352904022855521) := hBridge15.trans hBridge14
  have hInt17 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (245873014473370340352904022855521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((93367512083628986709259859439950148884521 : Int) * 245873014473370340352904022855521 + (4534382194193421014062500000000 : Int) * 6146825361834258508822600571388025000000) * (6146825361834258508822600571388025000000 : Int) = (93480871638483822234611421939950148884521 : Int) * 6146825361834258508822600571388025000000 * 245873014473370340352904022855521 := rfl
  have hBridge21 : ((q11EdgeS001G037082F01U ^ 2) + (q11EdgeS001G037082Y ^ 2)) = N3.frac (93480871638483822234611421939950148884521) (6146825361834258508822600571388025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G037082F01LogArgument = N3.frac (93480871638483822234611421939950148884521) (6146825361834258508822600571388025000000) := rfl
  have hInt23 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (93480871638483822234611421939950148884521 : Int) * 6146825361834258508822600571388025000000 = (93480871638483822234611421939950148884521 : Int) * 6146825361834258508822600571388025000000 := rfl
  have hBridge26 : ((q11EdgeS001G037082F01U ^ 2) + (q11EdgeS001G037082Y ^ 2)) = q11EdgeS001G037082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G037082F01AtanArgument_exact : q11EdgeS001G037082F01U / q11EdgeS001G037082Y = q11EdgeS001G037082F01AtanArgument := by
  have hBridge1 : q11EdgeS001G037082F01U = N3.frac (305560979321033376461) (78401692340371445000) := rfl
  have hBridge2 : q11EdgeS001G037082Y = N3.frac (2129408883750000) (15680338468074289) := rfl
  have hInt3 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10647044418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2129408883750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (305560979321033376461 : Int) * 15680338468074289 * (10647044418750000000 : Int) = (305560979321033376461 : Int) * 78401692340371445000 * (2129408883750000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G037082F01U / q11EdgeS001G037082Y) = N3.frac (305560979321033376461) (10647044418750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G037082F01AtanArgument = N3.frac (305560979321033376461) (10647044418750000000) := rfl
  have hInt10 : (10647044418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10647044418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (305560979321033376461 : Int) * 10647044418750000000 = (305560979321033376461 : Int) * 10647044418750000000 := rfl
  have hBridge13 : (q11EdgeS001G037082F01U / q11EdgeS001G037082Y) = q11EdgeS001G037082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G037082F01LogK : Int := 4
def q11EdgeS001G037082F01LogDown : Rat := ((522542630193 : Rat) / 549755813888)
def q11EdgeS001G037082F01LogUp : Rat := ((1045085260387 : Rat) / 1099511627776)
def q11EdgeS001G037082F01LogY : Rat := ((-27213183695 : Rat) / 1072298444081)
theorem q11EdgeS001G037082F01LogK_exact : logRed q11EdgeS001G037082F01LogArgument = q11EdgeS001G037082F01LogK := by
  have hBridge1 : q11EdgeS001G037082F01LogArgument = N3.frac (93480871638483822234611421939950148884521) (6146825361834258508822600571388025000000) := rfl
  have hInt2 : (6146825361834258508822600571388025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1997699643983822012259857076968530297881 : Int) * 93480871638483822234611421939950148884521 + (-30381000434957840973730333504285745941760 : Int) * 6146825361834258508822600571388025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G037082F01LogArgument.num = (93480871638483822234611421939950148884521 : Int) ∧ q11EdgeS001G037082F01LogArgument.den = (6146825361834258508822600571388025000000 : Nat) := N3.canonical hInt2 (1997699643983822012259857076968530297881) (-30381000434957840973730333504285745941760) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 93480871638483822234611421939950148884521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (93480871638483822234611421939950148884521 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 93480871638483822234611421939950148884521 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6146825361834258508822600571388025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6146825361834258508822600571388025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6146825361834258508822600571388025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (98349205789348136141161609142208400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (93480871638483822234611421939950148884521 : Int) * 1 * (98349205789348136141161609142208400000000 : Int) = (93480871638483822234611421939950148884521 : Int) * 6146825361834258508822600571388025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G037082F01LogArgument / pow2z (4 : Int)) = N3.frac (93480871638483822234611421939950148884521) (98349205789348136141161609142208400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (98349205789348136141161609142208400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98349205789348136141161609142208399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (93480871638483822234611421939950148884521 : Int) * 3 ≤ (4 : Int) * 98349205789348136141161609142208400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 112954208241941077860812170748983153346437 rfl
  have hBridge42 : (q11EdgeS001G037082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (98349205789348136141161609142208400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98349205789348136141161609142208399999999 rfl
  have hInt45 : (2 : Int) * 98349205789348136141161609142208400000000 ≤ (93480871638483822234611421939950148884521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83744203336755194421511047535433646653563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G037082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 132 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G037082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G037082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 93480871638483822234611421939950148884521 : Int) - (Nat.log2 6146825361834258508822600571388025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G037082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS001G037082F01LogDown_exact : rdn (q11EdgeS001G037082F01LogArgument / pow2z q11EdgeS001G037082F01LogK) = q11EdgeS001G037082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G037082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G037082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G037082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082F01LogArgument = N3.frac (93480871638483822234611421939950148884521) (6146825361834258508822600571388025000000) := rfl
  have hInt10 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (98349205789348136141161609142208400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93480871638483822234611421939950148884521 : Int) * 1 * (98349205789348136141161609142208400000000 : Int) = (93480871638483822234611421939950148884521 : Int) * 6146825361834258508822600571388025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082F01LogArgument / pow2z q11EdgeS001G037082F01LogK) = N3.frac (93480871638483822234611421939950148884521) (98349205789348136141161609142208400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (98349205789348136141161609142208400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1045085260386 : Int) * 98349205789348136141161609142208400000000 ≤ (93480871638483822234611421939950148884521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31464065530168761144924107236792960055296 rfl
  have hInt18 : (93480871638483822234611421939950148884521 : Int) * 1099511627776 < ((1045085260386 : Int)+1) * 98349205789348136141161609142208400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66885140259179374996237501905415439944703 rfl
  have hBridge19 : (rdn (q11EdgeS001G037082F01LogArgument / pow2z q11EdgeS001G037082F01LogK)) = N3.frac (1045085260386) 1099511627776 := root129_rdn_cert (1045085260386 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G037082F01LogDown = N3.frac (522542630193) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1045085260386 : Int) * 549755813888 = (522542630193 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G037082F01LogArgument / pow2z q11EdgeS001G037082F01LogK)) = q11EdgeS001G037082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G037082F01LogUp_exact : rup (q11EdgeS001G037082F01LogArgument / pow2z q11EdgeS001G037082F01LogK) = q11EdgeS001G037082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G037082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G037082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G037082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082F01LogArgument = N3.frac (93480871638483822234611421939950148884521) (6146825361834258508822600571388025000000) := rfl
  have hInt10 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (98349205789348136141161609142208400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93480871638483822234611421939950148884521 : Int) * 1 * (98349205789348136141161609142208400000000 : Int) = (93480871638483822234611421939950148884521 : Int) * 6146825361834258508822600571388025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082F01LogArgument / pow2z q11EdgeS001G037082F01LogK) = N3.frac (93480871638483822234611421939950148884521) (98349205789348136141161609142208400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (98349205789348136141161609142208400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1045085260387 : Int)-1) * 98349205789348136141161609142208400000000 < (93480871638483822234611421939950148884521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31464065530168761144924107236792960055295 rfl
  have hInt18 : (93480871638483822234611421939950148884521 : Int) * 1099511627776 ≤ (1045085260387 : Int) * 98349205789348136141161609142208400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66885140259179374996237501905415439944704 rfl
  have hBridge19 : (rup (q11EdgeS001G037082F01LogArgument / pow2z q11EdgeS001G037082F01LogK)) = N3.frac (1045085260387) 1099511627776 := root129_rup_cert (1045085260387 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G037082F01LogUp = N3.frac (1045085260387) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1045085260387 : Int) * 1099511627776 = (1045085260387 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G037082F01LogArgument / pow2z q11EdgeS001G037082F01LogK)) = q11EdgeS001G037082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G037082F01LogY_exact : logCoordinate q11EdgeS001G037082F01LogDown = q11EdgeS001G037082F01LogY := by
  have hBridge1 : q11EdgeS001G037082F01LogDown = N3.frac (522542630193) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((522542630193 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-27213183695 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G037082F01LogDown - (1 : Rat)) = N3.frac (-27213183695) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((522542630193 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1072298444081 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G037082F01LogDown + (1 : Rat)) = N3.frac (1072298444081) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1072298444081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1072298444081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-27213183695 : Int) * 549755813888 * (1072298444081 : Int) = (-27213183695 : Int) * 549755813888 * (1072298444081 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G037082F01LogDown - (1 : Rat)) / (q11EdgeS001G037082F01LogDown + (1 : Rat))) = N3.frac (-27213183695) (1072298444081) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G037082F01LogDown = ((q11EdgeS001G037082F01LogDown - (1 : Rat)) / (q11EdgeS001G037082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G037082F01LogDown = N3.frac (-27213183695) (1072298444081) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G037082F01LogY = N3.frac (-27213183695) (1072298444081) := rfl
  have hInt23 : (1072298444081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1072298444081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-27213183695 : Int) * 1072298444081 = (-27213183695 : Int) * 1072298444081 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G037082F01LogDown = q11EdgeS001G037082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G037082F01LogH0 : Rat := ((1393103092565030360004775506558250033753923975180642060635390296721693444422337991106772616415039238711256370697094620239868 : Rat) / 1392803959813906909364797436640885133936569479005870764463162990481005402196605734198616338001321938922270080485664338979093)
def q11EdgeS001G037082F01LogH1 : Rat := ((403929208629479404191702126993633286127823185272602920033058467593367668933054398773848135721783111 : Rat) / 1211319311937873547192761955936593216383710314502950526596960816625789933689872306881755773450421813)
def q11EdgeS001G037082F01LogH2 : Rat := ((1053967303431237370465331653223266680857945365321210229907694644385272378208 : Rat) / 5267412061600145069588237603363797266779488814087574121538155295854738666665)
def q11EdgeS001G037082F01LogH3 : Rat := ((130953018073924765013461001401772895015079336069679 : Rat) / 916211920449055480528420330348599158424933872065653)
def q11EdgeS001G037082F01LogH4 : Rat := ((12654728501265228647957396 : Rat) / 113832571364674814909521539)
def q11EdgeS001G037082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G037082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G037082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G037082F01LogP1 : Rat := ((740557366817813853025 : Rat) / 1149823953178533483934561)
def q11EdgeS001G037082F01LogP2 : Rat := ((548425213548134102417829762499596301650625 : Rat) / 1322095123303110361512872049565078150685330262721)
def q11EdgeS001G037082F01LogP3 : Rat := ((406140332041703442089180221950831939742043808713687798649390625 : Rat) / 1520176641154443021526186898517690408882969354715028606504518122901800481)
def q11EdgeS001G037082F01LogP4 : Rat := ((300770214855316493042575199226560915781273233182291956106618166425482288099562890625 : Rat) / 1747935515061866590465745968162472173713867697695455305334719793110807985122470861301234882323841)
def q11EdgeS001G037082F01LogP5 : Rat := ((222737598330481301469950289477126218077308320146737519826414231319822378941549801607192726150337900390625 : Rat) / 2009818123829591499804902505975303223573693331898803411923756119020209815579517653966257341993249551114386840527654168801)
def q11EdgeS001G037082F01LogP6 : Rat := ((164949969310945123633024034983974751801375738947802595796115744843694516222165559816855676449556176450013134817895683837890625 : Rat) / 2310937020311604228402991632751799199419515541066147668712083385995465662861160022830613401266345384126556264785879229975475226998877471531831361)
theorem q11EdgeS001G037082F01LogH6_exact : hsum (q11EdgeS001G037082F01LogY ^ 2) 6 0 = q11EdgeS001G037082F01LogH6 := by
  have hBridge1 : q11EdgeS001G037082F01LogY = N3.frac (-27213183695) (1072298444081) := rfl
  have hInt2 : (1072298444081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1072298444081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1149823953178533483934561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27213183695 : Int) * (-27213183695 : Int) * (1149823953178533483934561 : Int) = (740557366817813853025 : Int) * 1072298444081 * 1072298444081 := rfl
  have hBridge6 : (q11EdgeS001G037082F01LogY * q11EdgeS001G037082F01LogY) = N3.frac (740557366817813853025) (1149823953178533483934561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F01LogY ^ 2) = (q11EdgeS001G037082F01LogY * q11EdgeS001G037082F01LogY) := pow_two q11EdgeS001G037082F01LogY
  have hBridge8 : (q11EdgeS001G037082F01LogY ^ 2) = N3.frac (740557366817813853025) (1149823953178533483934561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G037082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G037082F01LogH5_exact : hsum (q11EdgeS001G037082F01LogY ^ 2) 5 1 = q11EdgeS001G037082F01LogH5 := by
  have hBridge1 : q11EdgeS001G037082F01LogY = N3.frac (-27213183695) (1072298444081) := rfl
  have hInt2 : (1072298444081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1072298444081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1149823953178533483934561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27213183695 : Int) * (-27213183695 : Int) * (1149823953178533483934561 : Int) = (740557366817813853025 : Int) * 1072298444081 * 1072298444081 := rfl
  have hBridge6 : (q11EdgeS001G037082F01LogY * q11EdgeS001G037082F01LogY) = N3.frac (740557366817813853025) (1149823953178533483934561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F01LogY ^ 2) = (q11EdgeS001G037082F01LogY * q11EdgeS001G037082F01LogY) := pow_two q11EdgeS001G037082F01LogY
  have hBridge8 : (q11EdgeS001G037082F01LogY ^ 2) = N3.frac (740557366817813853025) (1149823953178533483934561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1149823953178533483934561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (740557366817813853025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1149823953178533483934561 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G037082F01LogY ^ 2) * q11EdgeS001G037082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G037082F01LogY ^ 2) * q11EdgeS001G037082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G037082F01LogY ^ 2) * q11EdgeS001G037082F01LogH6)) = q11EdgeS001G037082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082F01LogY ^ 2) 5 0 q11EdgeS001G037082F01LogH6 q11EdgeS001G037082F01LogH5 q11EdgeS001G037082F01LogH6_exact hBridge32
theorem q11EdgeS001G037082F01LogH4_exact : hsum (q11EdgeS001G037082F01LogY ^ 2) 4 2 = q11EdgeS001G037082F01LogH4 := by
  have hBridge1 : q11EdgeS001G037082F01LogY = N3.frac (-27213183695) (1072298444081) := rfl
  have hInt2 : (1072298444081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1072298444081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1149823953178533483934561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27213183695 : Int) * (-27213183695 : Int) * (1149823953178533483934561 : Int) = (740557366817813853025 : Int) * 1072298444081 * 1072298444081 := rfl
  have hBridge6 : (q11EdgeS001G037082F01LogY * q11EdgeS001G037082F01LogY) = N3.frac (740557366817813853025) (1149823953178533483934561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F01LogY ^ 2) = (q11EdgeS001G037082F01LogY * q11EdgeS001G037082F01LogY) := pow_two q11EdgeS001G037082F01LogY
  have hBridge8 : (q11EdgeS001G037082F01LogY ^ 2) = N3.frac (740557366817813853025) (1149823953178533483934561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082F01LogH4 = N3.frac (12654728501265228647957396) (113832571364674814909521539) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1149823953178533483934561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12648063484963868323280171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (740557366817813853025 : Int) * (1 : Int) * (12648063484963868323280171 : Int) = (740557366817813853025 : Int) * 1149823953178533483934561 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G037082F01LogY ^ 2) * q11EdgeS001G037082F01LogH5) = N3.frac (740557366817813853025) (12648063484963868323280171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12648063484963868323280171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (113832571364674814909521539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12648063484963868323280171 + (740557366817813853025 : Int) * 9) * (113832571364674814909521539 : Int) = (12654728501265228647957396 : Int) * 9 * 12648063484963868323280171 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G037082F01LogY ^ 2) * q11EdgeS001G037082F01LogH5)) = N3.frac (12654728501265228647957396) (113832571364674814909521539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (113832571364674814909521539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (113832571364674814909521539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12654728501265228647957396 : Int) * 113832571364674814909521539 = (12654728501265228647957396 : Int) * 113832571364674814909521539 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G037082F01LogY ^ 2) * q11EdgeS001G037082F01LogH5)) = q11EdgeS001G037082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082F01LogY ^ 2) 4 1 q11EdgeS001G037082F01LogH5 q11EdgeS001G037082F01LogH4 q11EdgeS001G037082F01LogH5_exact hBridge32
theorem q11EdgeS001G037082F01LogH3_exact : hsum (q11EdgeS001G037082F01LogY ^ 2) 3 3 = q11EdgeS001G037082F01LogH3 := by
  have hBridge1 : q11EdgeS001G037082F01LogY = N3.frac (-27213183695) (1072298444081) := rfl
  have hInt2 : (1072298444081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1072298444081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1149823953178533483934561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27213183695 : Int) * (-27213183695 : Int) * (1149823953178533483934561 : Int) = (740557366817813853025 : Int) * 1072298444081 * 1072298444081 := rfl
  have hBridge6 : (q11EdgeS001G037082F01LogY * q11EdgeS001G037082F01LogY) = N3.frac (740557366817813853025) (1149823953178533483934561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F01LogY ^ 2) = (q11EdgeS001G037082F01LogY * q11EdgeS001G037082F01LogY) := pow_two q11EdgeS001G037082F01LogY
  have hBridge8 : (q11EdgeS001G037082F01LogY ^ 2) = N3.frac (740557366817813853025) (1149823953178533483934561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082F01LogH3 = N3.frac (130953018073924765013461001401772895015079336069679) (916211920449055480528420330348599158424933872065653) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082F01LogH4 = N3.frac (12654728501265228647957396) (113832571364674814909521539) := rfl
  have hInt19 : (1149823953178533483934561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (113832571364674814909521539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (130887417207007925789774332906942736917847696009379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (740557366817813853025 : Int) * (12654728501265228647957396 : Int) * (130887417207007925789774332906942736917847696009379 : Int) = (9371552416691317669524070690022585318805722900 : Int) * 1149823953178533483934561 * 113832571364674814909521539 := rfl
  have hBridge23 : ((q11EdgeS001G037082F01LogY ^ 2) * q11EdgeS001G037082F01LogH4) = N3.frac (9371552416691317669524070690022585318805722900) (130887417207007925789774332906942736917847696009379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (130887417207007925789774332906942736917847696009379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (916211920449055480528420330348599158424933872065653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 130887417207007925789774332906942736917847696009379 + (9371552416691317669524070690022585318805722900 : Int) * 7) * (916211920449055480528420330348599158424933872065653 : Int) = (130953018073924765013461001401772895015079336069679 : Int) * 7 * 130887417207007925789774332906942736917847696009379 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G037082F01LogY ^ 2) * q11EdgeS001G037082F01LogH4)) = N3.frac (130953018073924765013461001401772895015079336069679) (916211920449055480528420330348599158424933872065653) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (916211920449055480528420330348599158424933872065653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (916211920449055480528420330348599158424933872065653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (130953018073924765013461001401772895015079336069679 : Int) * 916211920449055480528420330348599158424933872065653 = (130953018073924765013461001401772895015079336069679 : Int) * 916211920449055480528420330348599158424933872065653 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G037082F01LogY ^ 2) * q11EdgeS001G037082F01LogH4)) = q11EdgeS001G037082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082F01LogY ^ 2) 3 2 q11EdgeS001G037082F01LogH4 q11EdgeS001G037082F01LogH3 q11EdgeS001G037082F01LogH4_exact hBridge32
theorem q11EdgeS001G037082F01LogH2_exact : hsum (q11EdgeS001G037082F01LogY ^ 2) 2 4 = q11EdgeS001G037082F01LogH2 := by
  have hBridge1 : q11EdgeS001G037082F01LogY = N3.frac (-27213183695) (1072298444081) := rfl
  have hInt2 : (1072298444081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1072298444081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1149823953178533483934561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27213183695 : Int) * (-27213183695 : Int) * (1149823953178533483934561 : Int) = (740557366817813853025 : Int) * 1072298444081 * 1072298444081 := rfl
  have hBridge6 : (q11EdgeS001G037082F01LogY * q11EdgeS001G037082F01LogY) = N3.frac (740557366817813853025) (1149823953178533483934561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F01LogY ^ 2) = (q11EdgeS001G037082F01LogY * q11EdgeS001G037082F01LogY) := pow_two q11EdgeS001G037082F01LogY
  have hBridge8 : (q11EdgeS001G037082F01LogY ^ 2) = N3.frac (740557366817813853025) (1149823953178533483934561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082F01LogH2 = N3.frac (1053967303431237370465331653223266680857945365321210229907694644385272378208) (5267412061600145069588237603363797266779488814087574121538155295854738666665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082F01LogH3 = N3.frac (130953018073924765013461001401772895015079336069679) (916211920449055480528420330348599158424933872065653) := rfl
  have hInt19 : (1149823953178533483934561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (916211920449055480528420330348599158424933872065653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1053482412320029013917647520672759453355897762817514824307631059170947733333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (740557366817813853025 : Int) * (130953018073924765013461001401772895015079336069679 : Int) * (1053482412320029013917647520672759453355897762817514824307631059170947733333 : Int) = (96978222241671309536826510101445500409520500739081120012717042864928975 : Int) * 1149823953178533483934561 * 916211920449055480528420330348599158424933872065653 := rfl
  have hBridge23 : ((q11EdgeS001G037082F01LogY ^ 2) * q11EdgeS001G037082F01LogH3) = N3.frac (96978222241671309536826510101445500409520500739081120012717042864928975) (1053482412320029013917647520672759453355897762817514824307631059170947733333) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1053482412320029013917647520672759453355897762817514824307631059170947733333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5267412061600145069588237603363797266779488814087574121538155295854738666665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1053482412320029013917647520672759453355897762817514824307631059170947733333 + (96978222241671309536826510101445500409520500739081120012717042864928975 : Int) * 5) * (5267412061600145069588237603363797266779488814087574121538155295854738666665 : Int) = (1053967303431237370465331653223266680857945365321210229907694644385272378208 : Int) * 5 * 1053482412320029013917647520672759453355897762817514824307631059170947733333 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G037082F01LogY ^ 2) * q11EdgeS001G037082F01LogH3)) = N3.frac (1053967303431237370465331653223266680857945365321210229907694644385272378208) (5267412061600145069588237603363797266779488814087574121538155295854738666665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5267412061600145069588237603363797266779488814087574121538155295854738666665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5267412061600145069588237603363797266779488814087574121538155295854738666665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1053967303431237370465331653223266680857945365321210229907694644385272378208 : Int) * 5267412061600145069588237603363797266779488814087574121538155295854738666665 = (1053967303431237370465331653223266680857945365321210229907694644385272378208 : Int) * 5267412061600145069588237603363797266779488814087574121538155295854738666665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G037082F01LogY ^ 2) * q11EdgeS001G037082F01LogH3)) = q11EdgeS001G037082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082F01LogY ^ 2) 2 3 q11EdgeS001G037082F01LogH3 q11EdgeS001G037082F01LogH2 q11EdgeS001G037082F01LogH3_exact hBridge32
theorem q11EdgeS001G037082F01LogH1_exact : hsum (q11EdgeS001G037082F01LogY ^ 2) 1 5 = q11EdgeS001G037082F01LogH1 := by
  have hBridge1 : q11EdgeS001G037082F01LogY = N3.frac (-27213183695) (1072298444081) := rfl
  have hInt2 : (1072298444081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1072298444081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1149823953178533483934561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27213183695 : Int) * (-27213183695 : Int) * (1149823953178533483934561 : Int) = (740557366817813853025 : Int) * 1072298444081 * 1072298444081 := rfl
  have hBridge6 : (q11EdgeS001G037082F01LogY * q11EdgeS001G037082F01LogY) = N3.frac (740557366817813853025) (1149823953178533483934561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F01LogY ^ 2) = (q11EdgeS001G037082F01LogY * q11EdgeS001G037082F01LogY) := pow_two q11EdgeS001G037082F01LogY
  have hBridge8 : (q11EdgeS001G037082F01LogY ^ 2) = N3.frac (740557366817813853025) (1149823953178533483934561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082F01LogH1 = N3.frac (403929208629479404191702126993633286127823185272602920033058467593367668933054398773848135721783111) (1211319311937873547192761955936593216383710314502950526596960816625789933689872306881755773450421813) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082F01LogH2 = N3.frac (1053967303431237370465331653223266680857945365321210229907694644385272378208) (5267412061600145069588237603363797266779488814087574121538155295854738666665) := rfl
  have hInt19 : (1149823953178533483934561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5267412061600145069588237603363797266779488814087574121538155295854738666665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1211319311937873547192761955936593216383710314502950526596960816625789933689872306881755773450421813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (740557366817813853025 : Int) * (1053967303431237370465331653223266680857945365321210229907694644385272378208 : Int) * (1211319311937873547192761955936593216383710314502950526596960816625789933689872306881755773450421813 : Int) = (156104650188221794114808348102213999919747104952744500738195384771024369763629813262877904975840 : Int) * 1149823953178533483934561 * 5267412061600145069588237603363797266779488814087574121538155295854738666665 := rfl
  have hBridge23 : ((q11EdgeS001G037082F01LogY ^ 2) * q11EdgeS001G037082F01LogH2) = N3.frac (156104650188221794114808348102213999919747104952744500738195384771024369763629813262877904975840) (1211319311937873547192761955936593216383710314502950526596960816625789933689872306881755773450421813) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1211319311937873547192761955936593216383710314502950526596960816625789933689872306881755773450421813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1211319311937873547192761955936593216383710314502950526596960816625789933689872306881755773450421813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1211319311937873547192761955936593216383710314502950526596960816625789933689872306881755773450421813 + (156104650188221794114808348102213999919747104952744500738195384771024369763629813262877904975840 : Int) * 3) * (1211319311937873547192761955936593216383710314502950526596960816625789933689872306881755773450421813 : Int) = (403929208629479404191702126993633286127823185272602920033058467593367668933054398773848135721783111 : Int) * 3 * 1211319311937873547192761955936593216383710314502950526596960816625789933689872306881755773450421813 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G037082F01LogY ^ 2) * q11EdgeS001G037082F01LogH2)) = N3.frac (403929208629479404191702126993633286127823185272602920033058467593367668933054398773848135721783111) (1211319311937873547192761955936593216383710314502950526596960816625789933689872306881755773450421813) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1211319311937873547192761955936593216383710314502950526596960816625789933689872306881755773450421813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1211319311937873547192761955936593216383710314502950526596960816625789933689872306881755773450421813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (403929208629479404191702126993633286127823185272602920033058467593367668933054398773848135721783111 : Int) * 1211319311937873547192761955936593216383710314502950526596960816625789933689872306881755773450421813 = (403929208629479404191702126993633286127823185272602920033058467593367668933054398773848135721783111 : Int) * 1211319311937873547192761955936593216383710314502950526596960816625789933689872306881755773450421813 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G037082F01LogY ^ 2) * q11EdgeS001G037082F01LogH2)) = q11EdgeS001G037082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082F01LogY ^ 2) 1 4 q11EdgeS001G037082F01LogH2 q11EdgeS001G037082F01LogH1 q11EdgeS001G037082F01LogH2_exact hBridge32
theorem q11EdgeS001G037082F01LogH0_exact : hsum (q11EdgeS001G037082F01LogY ^ 2) 0 6 = q11EdgeS001G037082F01LogH0 := by
  have hBridge1 : q11EdgeS001G037082F01LogY = N3.frac (-27213183695) (1072298444081) := rfl
  have hInt2 : (1072298444081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1072298444081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1149823953178533483934561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27213183695 : Int) * (-27213183695 : Int) * (1149823953178533483934561 : Int) = (740557366817813853025 : Int) * 1072298444081 * 1072298444081 := rfl
  have hBridge6 : (q11EdgeS001G037082F01LogY * q11EdgeS001G037082F01LogY) = N3.frac (740557366817813853025) (1149823953178533483934561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F01LogY ^ 2) = (q11EdgeS001G037082F01LogY * q11EdgeS001G037082F01LogY) := pow_two q11EdgeS001G037082F01LogY
  have hBridge8 : (q11EdgeS001G037082F01LogY ^ 2) = N3.frac (740557366817813853025) (1149823953178533483934561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082F01LogH0 = N3.frac (1393103092565030360004775506558250033753923975180642060635390296721693444422337991106772616415039238711256370697094620239868) (1392803959813906909364797436640885133936569479005870764463162990481005402196605734198616338001321938922270080485664338979093) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082F01LogH1 = N3.frac (403929208629479404191702126993633286127823185272602920033058467593367668933054398773848135721783111) (1211319311937873547192761955936593216383710314502950526596960816625789933689872306881755773450421813) := rfl
  have hInt19 : (1149823953178533483934561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1211319311937873547192761955936593216383710314502950526596960816625789933689872306881755773450421813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1392803959813906909364797436640885133936569479005870764463162990481005402196605734198616338001321938922270080485664338979093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (740557366817813853025 : Int) * (403929208629479404191702126993633286127823185272602920033058467593367668933054398773848135721783111 : Int) * (1392803959813906909364797436640885133936569479005870764463162990481005402196605734198616338001321938922270080485664338979093 : Int) = (299132751123450639978069917364899817354496174771296172227306240688042225732256908156278413717299788986290211430281260775 : Int) * 1149823953178533483934561 * 1211319311937873547192761955936593216383710314502950526596960816625789933689872306881755773450421813 := rfl
  have hBridge23 : ((q11EdgeS001G037082F01LogY ^ 2) * q11EdgeS001G037082F01LogH1) = N3.frac (299132751123450639978069917364899817354496174771296172227306240688042225732256908156278413717299788986290211430281260775) (1392803959813906909364797436640885133936569479005870764463162990481005402196605734198616338001321938922270080485664338979093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1392803959813906909364797436640885133936569479005870764463162990481005402196605734198616338001321938922270080485664338979093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1392803959813906909364797436640885133936569479005870764463162990481005402196605734198616338001321938922270080485664338979093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1392803959813906909364797436640885133936569479005870764463162990481005402196605734198616338001321938922270080485664338979093 + (299132751123450639978069917364899817354496174771296172227306240688042225732256908156278413717299788986290211430281260775 : Int) * 1) * (1392803959813906909364797436640885133936569479005870764463162990481005402196605734198616338001321938922270080485664338979093 : Int) = (1393103092565030360004775506558250033753923975180642060635390296721693444422337991106772616415039238711256370697094620239868 : Int) * 1 * 1392803959813906909364797436640885133936569479005870764463162990481005402196605734198616338001321938922270080485664338979093 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G037082F01LogY ^ 2) * q11EdgeS001G037082F01LogH1)) = N3.frac (1393103092565030360004775506558250033753923975180642060635390296721693444422337991106772616415039238711256370697094620239868) (1392803959813906909364797436640885133936569479005870764463162990481005402196605734198616338001321938922270080485664338979093) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1392803959813906909364797436640885133936569479005870764463162990481005402196605734198616338001321938922270080485664338979093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1392803959813906909364797436640885133936569479005870764463162990481005402196605734198616338001321938922270080485664338979093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1393103092565030360004775506558250033753923975180642060635390296721693444422337991106772616415039238711256370697094620239868 : Int) * 1392803959813906909364797436640885133936569479005870764463162990481005402196605734198616338001321938922270080485664338979093 = (1393103092565030360004775506558250033753923975180642060635390296721693444422337991106772616415039238711256370697094620239868 : Int) * 1392803959813906909364797436640885133936569479005870764463162990481005402196605734198616338001321938922270080485664338979093 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G037082F01LogY ^ 2) * q11EdgeS001G037082F01LogH1)) = q11EdgeS001G037082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082F01LogY ^ 2) 0 5 q11EdgeS001G037082F01LogH1 q11EdgeS001G037082F01LogH0 q11EdgeS001G037082F01LogH1_exact hBridge32
theorem q11EdgeS001G037082F01LogP0_exact : (q11EdgeS001G037082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G037082F01LogP0 := by
  have hBridge1 : q11EdgeS001G037082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G037082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G037082F01LogP1_exact : (q11EdgeS001G037082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G037082F01LogP1 := by
  have hBridge1 : q11EdgeS001G037082F01LogP1 = N3.frac (740557366817813853025) (1149823953178533483934561) := rfl
  have hBridge2 : q11EdgeS001G037082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G037082F01LogY = N3.frac (-27213183695) (1072298444081) := rfl
  have hInt4 : (1072298444081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1072298444081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1149823953178533483934561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27213183695 : Int) * (-27213183695 : Int) * (1149823953178533483934561 : Int) = (740557366817813853025 : Int) * 1072298444081 * 1072298444081 := rfl
  have hBridge8 : (q11EdgeS001G037082F01LogY * q11EdgeS001G037082F01LogY) = N3.frac (740557366817813853025) (1149823953178533483934561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082F01LogY ^ 2) = (q11EdgeS001G037082F01LogY * q11EdgeS001G037082F01LogY) := pow_two q11EdgeS001G037082F01LogY
  have hBridge10 : (q11EdgeS001G037082F01LogY ^ 2) = N3.frac (740557366817813853025) (1149823953178533483934561) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1149823953178533483934561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1149823953178533483934561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (740557366817813853025 : Int) * (1149823953178533483934561 : Int) = (740557366817813853025 : Int) * 1 * 1149823953178533483934561 := rfl
  have hBridge15 : (q11EdgeS001G037082F01LogP0 * (q11EdgeS001G037082F01LogY ^ 2)) = N3.frac (740557366817813853025) (1149823953178533483934561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1149823953178533483934561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1149823953178533483934561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (740557366817813853025 : Int) * 1149823953178533483934561 = (740557366817813853025 : Int) * 1149823953178533483934561 := rfl
  have hBridge19 : (q11EdgeS001G037082F01LogP0 * (q11EdgeS001G037082F01LogY ^ 2)) = q11EdgeS001G037082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082F01LogY ^ 2) 0 q11EdgeS001G037082F01LogP0 q11EdgeS001G037082F01LogP1 q11EdgeS001G037082F01LogP0_exact hBridge19
theorem q11EdgeS001G037082F01LogP2_exact : (q11EdgeS001G037082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G037082F01LogP2 := by
  have hBridge1 : q11EdgeS001G037082F01LogP2 = N3.frac (548425213548134102417829762499596301650625) (1322095123303110361512872049565078150685330262721) := rfl
  have hBridge2 : q11EdgeS001G037082F01LogP1 = N3.frac (740557366817813853025) (1149823953178533483934561) := rfl
  have hBridge3 : q11EdgeS001G037082F01LogY = N3.frac (-27213183695) (1072298444081) := rfl
  have hInt4 : (1072298444081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1072298444081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1149823953178533483934561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27213183695 : Int) * (-27213183695 : Int) * (1149823953178533483934561 : Int) = (740557366817813853025 : Int) * 1072298444081 * 1072298444081 := rfl
  have hBridge8 : (q11EdgeS001G037082F01LogY * q11EdgeS001G037082F01LogY) = N3.frac (740557366817813853025) (1149823953178533483934561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082F01LogY ^ 2) = (q11EdgeS001G037082F01LogY * q11EdgeS001G037082F01LogY) := pow_two q11EdgeS001G037082F01LogY
  have hBridge10 : (q11EdgeS001G037082F01LogY ^ 2) = N3.frac (740557366817813853025) (1149823953178533483934561) := hBridge9.trans hBridge8
  have hInt11 : (1149823953178533483934561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1149823953178533483934561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1322095123303110361512872049565078150685330262721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (740557366817813853025 : Int) * (740557366817813853025 : Int) * (1322095123303110361512872049565078150685330262721 : Int) = (548425213548134102417829762499596301650625 : Int) * 1149823953178533483934561 * 1149823953178533483934561 := rfl
  have hBridge15 : (q11EdgeS001G037082F01LogP1 * (q11EdgeS001G037082F01LogY ^ 2)) = N3.frac (548425213548134102417829762499596301650625) (1322095123303110361512872049565078150685330262721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1322095123303110361512872049565078150685330262721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1322095123303110361512872049565078150685330262721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (548425213548134102417829762499596301650625 : Int) * 1322095123303110361512872049565078150685330262721 = (548425213548134102417829762499596301650625 : Int) * 1322095123303110361512872049565078150685330262721 := rfl
  have hBridge19 : (q11EdgeS001G037082F01LogP1 * (q11EdgeS001G037082F01LogY ^ 2)) = q11EdgeS001G037082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082F01LogY ^ 2) 1 q11EdgeS001G037082F01LogP1 q11EdgeS001G037082F01LogP2 q11EdgeS001G037082F01LogP1_exact hBridge19
theorem q11EdgeS001G037082F01LogP3_exact : (q11EdgeS001G037082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G037082F01LogP3 := by
  have hBridge1 : q11EdgeS001G037082F01LogP3 = N3.frac (406140332041703442089180221950831939742043808713687798649390625) (1520176641154443021526186898517690408882969354715028606504518122901800481) := rfl
  have hBridge2 : q11EdgeS001G037082F01LogP2 = N3.frac (548425213548134102417829762499596301650625) (1322095123303110361512872049565078150685330262721) := rfl
  have hBridge3 : q11EdgeS001G037082F01LogY = N3.frac (-27213183695) (1072298444081) := rfl
  have hInt4 : (1072298444081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1072298444081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1149823953178533483934561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27213183695 : Int) * (-27213183695 : Int) * (1149823953178533483934561 : Int) = (740557366817813853025 : Int) * 1072298444081 * 1072298444081 := rfl
  have hBridge8 : (q11EdgeS001G037082F01LogY * q11EdgeS001G037082F01LogY) = N3.frac (740557366817813853025) (1149823953178533483934561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082F01LogY ^ 2) = (q11EdgeS001G037082F01LogY * q11EdgeS001G037082F01LogY) := pow_two q11EdgeS001G037082F01LogY
  have hBridge10 : (q11EdgeS001G037082F01LogY ^ 2) = N3.frac (740557366817813853025) (1149823953178533483934561) := hBridge9.trans hBridge8
  have hInt11 : (1322095123303110361512872049565078150685330262721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1149823953178533483934561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1520176641154443021526186898517690408882969354715028606504518122901800481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (548425213548134102417829762499596301650625 : Int) * (740557366817813853025 : Int) * (1520176641154443021526186898517690408882969354715028606504518122901800481 : Int) = (406140332041703442089180221950831939742043808713687798649390625 : Int) * 1322095123303110361512872049565078150685330262721 * 1149823953178533483934561 := rfl
  have hBridge15 : (q11EdgeS001G037082F01LogP2 * (q11EdgeS001G037082F01LogY ^ 2)) = N3.frac (406140332041703442089180221950831939742043808713687798649390625) (1520176641154443021526186898517690408882969354715028606504518122901800481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1520176641154443021526186898517690408882969354715028606504518122901800481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1520176641154443021526186898517690408882969354715028606504518122901800481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (406140332041703442089180221950831939742043808713687798649390625 : Int) * 1520176641154443021526186898517690408882969354715028606504518122901800481 = (406140332041703442089180221950831939742043808713687798649390625 : Int) * 1520176641154443021526186898517690408882969354715028606504518122901800481 := rfl
  have hBridge19 : (q11EdgeS001G037082F01LogP2 * (q11EdgeS001G037082F01LogY ^ 2)) = q11EdgeS001G037082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082F01LogY ^ 2) 2 q11EdgeS001G037082F01LogP2 q11EdgeS001G037082F01LogP3 q11EdgeS001G037082F01LogP2_exact hBridge19
theorem q11EdgeS001G037082F01LogP4_exact : (q11EdgeS001G037082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G037082F01LogP4 := by
  have hBridge1 : q11EdgeS001G037082F01LogP4 = N3.frac (300770214855316493042575199226560915781273233182291956106618166425482288099562890625) (1747935515061866590465745968162472173713867697695455305334719793110807985122470861301234882323841) := rfl
  have hBridge2 : q11EdgeS001G037082F01LogP3 = N3.frac (406140332041703442089180221950831939742043808713687798649390625) (1520176641154443021526186898517690408882969354715028606504518122901800481) := rfl
  have hBridge3 : q11EdgeS001G037082F01LogY = N3.frac (-27213183695) (1072298444081) := rfl
  have hInt4 : (1072298444081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1072298444081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1149823953178533483934561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27213183695 : Int) * (-27213183695 : Int) * (1149823953178533483934561 : Int) = (740557366817813853025 : Int) * 1072298444081 * 1072298444081 := rfl
  have hBridge8 : (q11EdgeS001G037082F01LogY * q11EdgeS001G037082F01LogY) = N3.frac (740557366817813853025) (1149823953178533483934561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082F01LogY ^ 2) = (q11EdgeS001G037082F01LogY * q11EdgeS001G037082F01LogY) := pow_two q11EdgeS001G037082F01LogY
  have hBridge10 : (q11EdgeS001G037082F01LogY ^ 2) = N3.frac (740557366817813853025) (1149823953178533483934561) := hBridge9.trans hBridge8
  have hInt11 : (1520176641154443021526186898517690408882969354715028606504518122901800481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1149823953178533483934561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1747935515061866590465745968162472173713867697695455305334719793110807985122470861301234882323841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (406140332041703442089180221950831939742043808713687798649390625 : Int) * (740557366817813853025 : Int) * (1747935515061866590465745968162472173713867697695455305334719793110807985122470861301234882323841 : Int) = (300770214855316493042575199226560915781273233182291956106618166425482288099562890625 : Int) * 1520176641154443021526186898517690408882969354715028606504518122901800481 * 1149823953178533483934561 := rfl
  have hBridge15 : (q11EdgeS001G037082F01LogP3 * (q11EdgeS001G037082F01LogY ^ 2)) = N3.frac (300770214855316493042575199226560915781273233182291956106618166425482288099562890625) (1747935515061866590465745968162472173713867697695455305334719793110807985122470861301234882323841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1747935515061866590465745968162472173713867697695455305334719793110807985122470861301234882323841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1747935515061866590465745968162472173713867697695455305334719793110807985122470861301234882323841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (300770214855316493042575199226560915781273233182291956106618166425482288099562890625 : Int) * 1747935515061866590465745968162472173713867697695455305334719793110807985122470861301234882323841 = (300770214855316493042575199226560915781273233182291956106618166425482288099562890625 : Int) * 1747935515061866590465745968162472173713867697695455305334719793110807985122470861301234882323841 := rfl
  have hBridge19 : (q11EdgeS001G037082F01LogP3 * (q11EdgeS001G037082F01LogY ^ 2)) = q11EdgeS001G037082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082F01LogY ^ 2) 3 q11EdgeS001G037082F01LogP3 q11EdgeS001G037082F01LogP4 q11EdgeS001G037082F01LogP3_exact hBridge19
theorem q11EdgeS001G037082F01LogP5_exact : (q11EdgeS001G037082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G037082F01LogP5 := by
  have hBridge1 : q11EdgeS001G037082F01LogP5 = N3.frac (222737598330481301469950289477126218077308320146737519826414231319822378941549801607192726150337900390625) (2009818123829591499804902505975303223573693331898803411923756119020209815579517653966257341993249551114386840527654168801) := rfl
  have hBridge2 : q11EdgeS001G037082F01LogP4 = N3.frac (300770214855316493042575199226560915781273233182291956106618166425482288099562890625) (1747935515061866590465745968162472173713867697695455305334719793110807985122470861301234882323841) := rfl
  have hBridge3 : q11EdgeS001G037082F01LogY = N3.frac (-27213183695) (1072298444081) := rfl
  have hInt4 : (1072298444081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1072298444081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1149823953178533483934561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27213183695 : Int) * (-27213183695 : Int) * (1149823953178533483934561 : Int) = (740557366817813853025 : Int) * 1072298444081 * 1072298444081 := rfl
  have hBridge8 : (q11EdgeS001G037082F01LogY * q11EdgeS001G037082F01LogY) = N3.frac (740557366817813853025) (1149823953178533483934561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082F01LogY ^ 2) = (q11EdgeS001G037082F01LogY * q11EdgeS001G037082F01LogY) := pow_two q11EdgeS001G037082F01LogY
  have hBridge10 : (q11EdgeS001G037082F01LogY ^ 2) = N3.frac (740557366817813853025) (1149823953178533483934561) := hBridge9.trans hBridge8
  have hInt11 : (1747935515061866590465745968162472173713867697695455305334719793110807985122470861301234882323841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1149823953178533483934561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2009818123829591499804902505975303223573693331898803411923756119020209815579517653966257341993249551114386840527654168801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (300770214855316493042575199226560915781273233182291956106618166425482288099562890625 : Int) * (740557366817813853025 : Int) * (2009818123829591499804902505975303223573693331898803411923756119020209815579517653966257341993249551114386840527654168801 : Int) = (222737598330481301469950289477126218077308320146737519826414231319822378941549801607192726150337900390625 : Int) * 1747935515061866590465745968162472173713867697695455305334719793110807985122470861301234882323841 * 1149823953178533483934561 := rfl
  have hBridge15 : (q11EdgeS001G037082F01LogP4 * (q11EdgeS001G037082F01LogY ^ 2)) = N3.frac (222737598330481301469950289477126218077308320146737519826414231319822378941549801607192726150337900390625) (2009818123829591499804902505975303223573693331898803411923756119020209815579517653966257341993249551114386840527654168801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2009818123829591499804902505975303223573693331898803411923756119020209815579517653966257341993249551114386840527654168801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2009818123829591499804902505975303223573693331898803411923756119020209815579517653966257341993249551114386840527654168801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (222737598330481301469950289477126218077308320146737519826414231319822378941549801607192726150337900390625 : Int) * 2009818123829591499804902505975303223573693331898803411923756119020209815579517653966257341993249551114386840527654168801 = (222737598330481301469950289477126218077308320146737519826414231319822378941549801607192726150337900390625 : Int) * 2009818123829591499804902505975303223573693331898803411923756119020209815579517653966257341993249551114386840527654168801 := rfl
  have hBridge19 : (q11EdgeS001G037082F01LogP4 * (q11EdgeS001G037082F01LogY ^ 2)) = q11EdgeS001G037082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082F01LogY ^ 2) 4 q11EdgeS001G037082F01LogP4 q11EdgeS001G037082F01LogP5 q11EdgeS001G037082F01LogP4_exact hBridge19
theorem q11EdgeS001G037082F01LogP6_exact : (q11EdgeS001G037082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G037082F01LogP6 := by
  have hBridge1 : q11EdgeS001G037082F01LogP6 = N3.frac (164949969310945123633024034983974751801375738947802595796115744843694516222165559816855676449556176450013134817895683837890625) (2310937020311604228402991632751799199419515541066147668712083385995465662861160022830613401266345384126556264785879229975475226998877471531831361) := rfl
  have hBridge2 : q11EdgeS001G037082F01LogP5 = N3.frac (222737598330481301469950289477126218077308320146737519826414231319822378941549801607192726150337900390625) (2009818123829591499804902505975303223573693331898803411923756119020209815579517653966257341993249551114386840527654168801) := rfl
  have hBridge3 : q11EdgeS001G037082F01LogY = N3.frac (-27213183695) (1072298444081) := rfl
  have hInt4 : (1072298444081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1072298444081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1149823953178533483934561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27213183695 : Int) * (-27213183695 : Int) * (1149823953178533483934561 : Int) = (740557366817813853025 : Int) * 1072298444081 * 1072298444081 := rfl
  have hBridge8 : (q11EdgeS001G037082F01LogY * q11EdgeS001G037082F01LogY) = N3.frac (740557366817813853025) (1149823953178533483934561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082F01LogY ^ 2) = (q11EdgeS001G037082F01LogY * q11EdgeS001G037082F01LogY) := pow_two q11EdgeS001G037082F01LogY
  have hBridge10 : (q11EdgeS001G037082F01LogY ^ 2) = N3.frac (740557366817813853025) (1149823953178533483934561) := hBridge9.trans hBridge8
  have hInt11 : (2009818123829591499804902505975303223573693331898803411923756119020209815579517653966257341993249551114386840527654168801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1149823953178533483934561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2310937020311604228402991632751799199419515541066147668712083385995465662861160022830613401266345384126556264785879229975475226998877471531831361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (222737598330481301469950289477126218077308320146737519826414231319822378941549801607192726150337900390625 : Int) * (740557366817813853025 : Int) * (2310937020311604228402991632751799199419515541066147668712083385995465662861160022830613401266345384126556264785879229975475226998877471531831361 : Int) = (164949969310945123633024034983974751801375738947802595796115744843694516222165559816855676449556176450013134817895683837890625 : Int) * 2009818123829591499804902505975303223573693331898803411923756119020209815579517653966257341993249551114386840527654168801 * 1149823953178533483934561 := rfl
  have hBridge15 : (q11EdgeS001G037082F01LogP5 * (q11EdgeS001G037082F01LogY ^ 2)) = N3.frac (164949969310945123633024034983974751801375738947802595796115744843694516222165559816855676449556176450013134817895683837890625) (2310937020311604228402991632751799199419515541066147668712083385995465662861160022830613401266345384126556264785879229975475226998877471531831361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2310937020311604228402991632751799199419515541066147668712083385995465662861160022830613401266345384126556264785879229975475226998877471531831361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2310937020311604228402991632751799199419515541066147668712083385995465662861160022830613401266345384126556264785879229975475226998877471531831361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (164949969310945123633024034983974751801375738947802595796115744843694516222165559816855676449556176450013134817895683837890625 : Int) * 2310937020311604228402991632751799199419515541066147668712083385995465662861160022830613401266345384126556264785879229975475226998877471531831361 = (164949969310945123633024034983974751801375738947802595796115744843694516222165559816855676449556176450013134817895683837890625 : Int) * 2310937020311604228402991632751799199419515541066147668712083385995465662861160022830613401266345384126556264785879229975475226998877471531831361 := rfl
  have hBridge19 : (q11EdgeS001G037082F01LogP5 * (q11EdgeS001G037082F01LogY ^ 2)) = q11EdgeS001G037082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082F01LogY ^ 2) 5 q11EdgeS001G037082F01LogP5 q11EdgeS001G037082F01LogP6 q11EdgeS001G037082F01LogP5_exact hBridge19
def q11EdgeS001G037082F01LogPositive : QI := ⟨((1496336966801 : Rat) / 549755813888), ((748168483401 : Rat) / 274877906944)⟩
theorem q11EdgeS001G037082F01LogPositive_exact : logPos q11EdgeS001G037082F01LogArgument q11EdgeS001G037082F01LogK = q11EdgeS001G037082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G037082F01LogArgument q11EdgeS001G037082F01LogK q11EdgeS001G037082F01LogDown q11EdgeS001G037082F01LogUp q11EdgeS001G037082F01LogY q11EdgeS001G037082F01LogH0 q11EdgeS001G037082F01LogP6 q11EdgeS001G037082F01LogPositive
    q11EdgeS001G037082F01LogDown_exact q11EdgeS001G037082F01LogUp_exact q11EdgeS001G037082F01LogY_exact q11EdgeS001G037082F01LogH0_exact q11EdgeS001G037082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082F01LogDown = N3.frac (522542630193) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G037082F01LogUp = N3.frac (1045085260387) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G037082F01LogY = N3.frac (-27213183695) (1072298444081) := rfl
  have hBridge7 : q11EdgeS001G037082F01LogH0 = N3.frac (1393103092565030360004775506558250033753923975180642060635390296721693444422337991106772616415039238711256370697094620239868) (1392803959813906909364797436640885133936569479005870764463162990481005402196605734198616338001321938922270080485664338979093) := rfl
  have hBridge8 : q11EdgeS001G037082F01LogP6 = N3.frac (164949969310945123633024034983974751801375738947802595796115744843694516222165559816855676449556176450013134817895683837890625) (2310937020311604228402991632751799199419515541066147668712083385995465662861160022830613401266345384126556264785879229975475226998877471531831361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (522542630193 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 522542630192 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G037082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1072298444081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1072298444080 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-27213183695 : Int) * 1 < (0 : Int) * 1072298444081 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27213183694 rfl
  have hBridge16 : q11EdgeS001G037082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G037082F01LogY) = N3.frac (27213183695) (1072298444081) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-27213183695) (1072298444081))
  have hInt18 : (1072298444081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1392803959813906909364797436640885133936569479005870764463162990481005402196605734198616338001321938922270080485664338979093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1493501519018308029217647779343758308270826742884748015398415701932685106559975948440578950661883508427520321305236511512908783888598533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-27213183695 : Int) * (1393103092565030360004775506558250033753923975180642060635390296721693444422337991106772616415039238711256370697094620239868 : Int) * (1493501519018308029217647779343758308270826742884748015398415701932685106559975948440578950661883508427520321305236511512908783888598533 : Int) = (-37910770364044759920061936937206335386285483563655433204114204562707999994542356913365879569098235163682374680019051103383792846552260 : Int) * 1072298444081 * 1392803959813906909364797436640885133936569479005870764463162990481005402196605734198616338001321938922270080485664338979093 := rfl
  have hBridge22 : (q11EdgeS001G037082F01LogY * q11EdgeS001G037082F01LogH0) = N3.frac (-37910770364044759920061936937206335386285483563655433204114204562707999994542356913365879569098235163682374680019051103383792846552260) (1493501519018308029217647779343758308270826742884748015398415701932685106559975948440578950661883508427520321305236511512908783888598533) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1493501519018308029217647779343758308270826742884748015398415701932685106559975948440578950661883508427520321305236511512908783888598533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1493501519018308029217647779343758308270826742884748015398415701932685106559975948440578950661883508427520321305236511512908783888598533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-37910770364044759920061936937206335386285483563655433204114204562707999994542356913365879569098235163682374680019051103383792846552260 : Int) * (1493501519018308029217647779343758308270826742884748015398415701932685106559975948440578950661883508427520321305236511512908783888598533 : Int) = (-75821540728089519840123873874412670772570967127310866408228409125415999989084713826731759138196470327364749360038102206767585693104520 : Int) * 1 * 1493501519018308029217647779343758308270826742884748015398415701932685106559975948440578950661883508427520321305236511512908783888598533 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G037082F01LogY * q11EdgeS001G037082F01LogH0)) = N3.frac (-75821540728089519840123873874412670772570967127310866408228409125415999989084713826731759138196470327364749360038102206767585693104520) (1493501519018308029217647779343758308270826742884748015398415701932685106559975948440578950661883508427520321305236511512908783888598533) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1072298444081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2310937020311604228402991632751799199419515541066147668712083385995465662861160022830613401266345384126556264785879229975475226998877471531831361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2478014171249315507905588475245416041990887953072029005060552459966867975607083199208025187592729470468062557922601348922276461699456595857146140064780624241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27213183695 : Int) * (164949969310945123633024034983974751801375738947802595796115744843694516222165559816855676449556176450013134817895683837890625 : Int) * (2478014171249315507905588475245416041990887953072029005060552459966867975607083199208025187592729470468062557922601348922276461699456595857146140064780624241 : Int) = (4488813815343362223489968832369011302012870137702918055997532531913207932417948809998604080525257630956040422962195617628160179443359375 : Int) * 1072298444081 * 2310937020311604228402991632751799199419515541066147668712083385995465662861160022830613401266345384126556264785879229975475226998877471531831361 := rfl
  have hBridge32 : ((-q11EdgeS001G037082F01LogY) * q11EdgeS001G037082F01LogP6) = N3.frac (4488813815343362223489968832369011302012870137702918055997532531913207932417948809998604080525257630956040422962195617628160179443359375) (2478014171249315507905588475245416041990887953072029005060552459966867975607083199208025187592729470468062557922601348922276461699456595857146140064780624241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1072298444081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1072298444081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1149823953178533483934561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-27213183695 : Int) * (-27213183695 : Int) * (1149823953178533483934561 : Int) = (740557366817813853025 : Int) * 1072298444081 * 1072298444081 := rfl
  have hBridge37 : (q11EdgeS001G037082F01LogY * q11EdgeS001G037082F01LogY) = N3.frac (740557366817813853025) (1149823953178533483934561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G037082F01LogY ^ 2) = (q11EdgeS001G037082F01LogY * q11EdgeS001G037082F01LogY) := pow_two q11EdgeS001G037082F01LogY
  have hBridge39 : (q11EdgeS001G037082F01LogY ^ 2) = N3.frac (740557366817813853025) (1149823953178533483934561) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1149823953178533483934561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1149823953178533483934561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1149823953178533483934561 - (740557366817813853025 : Int) * 1) * (1149823953178533483934561 : Int) = (1149083395811715670081536 : Int) * 1 * 1149823953178533483934561 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G037082F01LogY ^ 2)) = N3.frac (1149083395811715670081536) (1149823953178533483934561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2478014171249315507905588475245416041990887953072029005060552459966867975607083199208025187592729470468062557922601348922276461699456595857146140064780624241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1149823953178533483934561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2476418177667406989389482955642129834677661238129136640304913260903699850401455905909929439268252230901680985661290966402960228117084178149199176303395209216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1149083395811715670081536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4488813815343362223489968832369011302012870137702918055997532531913207932417948809998604080525257630956040422962195617628160179443359375 : Int) * 1149823953178533483934561 * (2476418177667406989389482955642129834677661238129136640304913260903699850401455905909929439268252230901680985661290966402960228117084178149199176303395209216 : Int) = (4488813815343362223489968832369011302012870137702918055997532531913207932417948809998604080525257630956040422962195617628160179443359375 : Int) * 2478014171249315507905588475245416041990887953072029005060552459966867975607083199208025187592729470468062557922601348922276461699456595857146140064780624241 * (1149083395811715670081536 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G037082F01LogY) * q11EdgeS001G037082F01LogP6) / ((1 : Rat) - (q11EdgeS001G037082F01LogY ^ 2))) = N3.frac (4488813815343362223489968832369011302012870137702918055997532531913207932417948809998604080525257630956040422962195617628160179443359375) (2476418177667406989389482955642129834677661238129136640304913260903699850401455905909929439268252230901680985661290966402960228117084178149199176303395209216) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2476418177667406989389482955642129834677661238129136640304913260903699850401455905909929439268252230901680985661290966402960228117084178149199176303395209216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1238209088833703494694741477821064917338830619064568320152456630451849925200727952954964719634126115450840492830645483201480114058542089074599588151697604608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (4488813815343362223489968832369011302012870137702918055997532531913207932417948809998604080525257630956040422962195617628160179443359375 : Int) * (1238209088833703494694741477821064917338830619064568320152456630451849925200727952954964719634126115450840492830645483201480114058542089074599588151697604608 : Int) = (4488813815343362223489968832369011302012870137702918055997532531913207932417948809998604080525257630956040422962195617628160179443359375 : Int) * 1 * 2476418177667406989389482955642129834677661238129136640304913260903699850401455905909929439268252230901680985661290966402960228117084178149199176303395209216 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G037082F01LogY) * q11EdgeS001G037082F01LogP6) / ((1 : Rat) - (q11EdgeS001G037082F01LogY ^ 2)))) = N3.frac (4488813815343362223489968832369011302012870137702918055997532531913207932417948809998604080525257630956040422962195617628160179443359375) (1238209088833703494694741477821064917338830619064568320152456630451849925200727952954964719634126115450840492830645483201480114058542089074599588151697604608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS001G037082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS001G037082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G037082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G037082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1045085260387 : Int) * 549755813888 - (522542630193 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G037082F01LogUp - q11EdgeS001G037082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1045085260386 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (522542630193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1045085260386 : Int) = (1 : Int) * 1099511627776 * (522542630193 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G037082F01LogUp - q11EdgeS001G037082F01LogDown) / q11EdgeS001G037082F01LogDown) = N3.frac (1) (1045085260386) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1493501519018308029217647779343758308270826742884748015398415701932685106559975948440578950661883508427520321305236511512908783888598533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1238209088833703494694741477821064917338830619064568320152456630451849925200727952954964719634126115450840492830645483201480114058542089074599588151697604608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (286026299520585507274485281376665995905269873003915281955217481634377332721368157132596850235483132669144153843879106619541906347523222576232504863042146664448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-75821540728089519840123873874412670772570967127310866408228409125415999989084713826731759138196470327364749360038102206767585693104520 : Int) * 1238209088833703494694741477821064917338830619064568320152456630451849925200727952954964719634126115450840492830645483201480114058542089074599588151697604608 - (4488813815343362223489968832369011302012870137702918055997532531913207932417948809998604080525257630956040422962195617628160179443359375 : Int) * 1493501519018308029217647779343758308270826742884748015398415701932685106559975948440578950661883508427520321305236511512908783888598533) * (286026299520585507274485281376665995905269873003915281955217481634377332721368157132596850235483132669144153843879106619541906347523222576232504863042146664448 : Int) = (-14520878915918235011124425287006294276461488946603031497625642650777712985020413337027647980817699392859880678344775192565328822087744852361630284601644372745 : Int) * 1493501519018308029217647779343758308270826742884748015398415701932685106559975948440578950661883508427520321305236511512908783888598533 * 1238209088833703494694741477821064917338830619064568320152456630451849925200727952954964719634126115450840492830645483201480114058542089074599588151697604608 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G037082F01LogY * q11EdgeS001G037082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G037082F01LogY) * q11EdgeS001G037082F01LogP6) / ((1 : Rat) - (q11EdgeS001G037082F01LogY ^ 2))))) = N3.frac (-14520878915918235011124425287006294276461488946603031497625642650777712985020413337027647980817699392859880678344775192565328822087744852361630284601644372745) (286026299520585507274485281376665995905269873003915281955217481634377332721368157132596850235483132669144153843879106619541906347523222576232504863042146664448) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G037082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (286026299520585507274485281376665995905269873003915281955217481634377332721368157132596850235483132669144153843879106619541906347523222576232504863042146664448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (136387967834751847874872818649609563782343803884465828874214878861607233391460493627832818143598142942974163934649995145579293416749583519092800551911424000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-14520878915918235011124425287006294276461488946603031497625642650777712985020413337027647980817699392859880678344775192565328822087744852361630284601644372745 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 286026299520585507274485281376665995905269873003915281955217481634377332721368157132596850235483132669144153843879106619541906347523222576232504863042146664448) * (136387967834751847874872818649609563782343803884465828874214878861607233391460493627832818143598142942974163934649995145579293416749583519092800551911424000000000000000000000 : Int) = (371223646830956883144095655532471741722838470794696889556547376300325509027045995633692039900943876840201158744226748521425265004556295678519087593164460933859595257904491107 : Int) * 286026299520585507274485281376665995905269873003915281955217481634377332721368157132596850235483132669144153843879106619541906347523222576232504863042146664448 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G037082F01LogY * q11EdgeS001G037082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G037082F01LogY) * q11EdgeS001G037082F01LogP6) / ((1 : Rat) - (q11EdgeS001G037082F01LogY ^ 2))))) + ((q11EdgeS001G037082F01LogK : Rat) * L2.lo)) = N3.frac (371223646830956883144095655532471741722838470794696889556547376300325509027045995633692039900943876840201158744226748521425265004556295678519087593164460933859595257904491107) (136387967834751847874872818649609563782343803884465828874214878861607233391460493627832818143598142942974163934649995145579293416749583519092800551911424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1493501519018308029217647779343758308270826742884748015398415701932685106559975948440578950661883508427520321305236511512908783888598533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1238209088833703494694741477821064917338830619064568320152456630451849925200727952954964719634126115450840492830645483201480114058542089074599588151697604608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (286026299520585507274485281376665995905269873003915281955217481634377332721368157132596850235483132669144153843879106619541906347523222576232504863042146664448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-75821540728089519840123873874412670772570967127310866408228409125415999989084713826731759138196470327364749360038102206767585693104520 : Int) * 1238209088833703494694741477821064917338830619064568320152456630451849925200727952954964719634126115450840492830645483201480114058542089074599588151697604608 + (4488813815343362223489968832369011302012870137702918055997532531913207932417948809998604080525257630956040422962195617628160179443359375 : Int) * 1493501519018308029217647779343758308270826742884748015398415701932685106559975948440578950661883508427520321305236511512908783888598533) * (286026299520585507274485281376665995905269873003915281955217481634377332721368157132596850235483132669144153843879106619541906347523222576232504863042146664448 : Int) = (-14520878915918235009050593304317660929209123346048548276095696647158964843149553307283745916040607042640525593142106167063638146679210477017420281698812341495 : Int) * 1493501519018308029217647779343758308270826742884748015398415701932685106559975948440578950661883508427520321305236511512908783888598533 * 1238209088833703494694741477821064917338830619064568320152456630451849925200727952954964719634126115450840492830645483201480114058542089074599588151697604608 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G037082F01LogY * q11EdgeS001G037082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G037082F01LogY) * q11EdgeS001G037082F01LogP6) / ((1 : Rat) - (q11EdgeS001G037082F01LogY ^ 2))))) = N3.frac (-14520878915918235009050593304317660929209123346048548276095696647158964843149553307283745916040607042640525593142106167063638146679210477017420281698812341495) (286026299520585507274485281376665995905269873003915281955217481634377332721368157132596850235483132669144153843879106619541906347523222576232504863042146664448) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (286026299520585507274485281376665995905269873003915281955217481634377332721368157132596850235483132669144153843879106619541906347523222576232504863042146664448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1045085260386 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (286026299520585507274485281376665995905269873003915281955217481634377332721368157132596850235483132669144153843879106619541906347523222576232504863042146664448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-14520878915918235009050593304317660929209123346048548276095696647158964843149553307283745916040607042640525593142106167063638146679210477017420281698812341495 : Int) * 1045085260386 + (1 : Int) * 286026299520585507274485281376665995905269873003915281955217481634377332721368157132596850235483132669144153843879106619541906347523222576232504863042146664448) * (286026299520585507274485281376665995905269873003915281955217481634377332721368157132596850235483132669144153843879106619541906347523222576232504863042146664448 : Int) = (-14520878915644547961340301890525916516267108784949818156775283061096581916215632602168380720900388640831510671650567386631364958391506126782426685687779732727 : Int) * 286026299520585507274485281376665995905269873003915281955217481634377332721368157132596850235483132669144153843879106619541906347523222576232504863042146664448 * 1045085260386 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G037082F01LogY * q11EdgeS001G037082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G037082F01LogY) * q11EdgeS001G037082F01LogP6) / ((1 : Rat) - (q11EdgeS001G037082F01LogY ^ 2))))) + ((q11EdgeS001G037082F01LogUp - q11EdgeS001G037082F01LogDown) / q11EdgeS001G037082F01LogDown)) = N3.frac (-14520878915644547961340301890525916516267108784949818156775283061096581916215632602168380720900388640831510671650567386631364958391506126782426685687779732727) (286026299520585507274485281376665995905269873003915281955217481634377332721368157132596850235483132669144153843879106619541906347523222576232504863042146664448) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G037082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (286026299520585507274485281376665995905269873003915281955217481634377332721368157132596850235483132669144153843879106619541906347523222576232504863042146664448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (136387967834751847874872818649609563782343803884465828874214878861607233391460493627832818143598142942974163934649995145579293416749583519092800551911424000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-14520878915644547961340301890525916516267108784949818156775283061096581916215632602168380720900388640831510671650567386631364958391506126782426685687779732727 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 286026299520585507274485281376665995905269873003915281955217481634377332721368157132596850235483132669144153843879106619541906347523222576232504863042146664448) * (136387967834751847874872818649609563782343803884465828874214878861607233391460493627832818143598142942974163934649995145579293416749583519092800551911424000000000000000000000 : Int) = (371223646831087387299697265999697159713185532565689110113031331245745198299271208999912884451459425250883244452671410776049889485314845918109432605974194100708221403959793053 : Int) * 286026299520585507274485281376665995905269873003915281955217481634377332721368157132596850235483132669144153843879106619541906347523222576232504863042146664448 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G037082F01LogY * q11EdgeS001G037082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G037082F01LogY) * q11EdgeS001G037082F01LogP6) / ((1 : Rat) - (q11EdgeS001G037082F01LogY ^ 2))))) + ((q11EdgeS001G037082F01LogUp - q11EdgeS001G037082F01LogDown) / q11EdgeS001G037082F01LogDown)) + ((q11EdgeS001G037082F01LogK : Rat) * L2.hi)) = N3.frac (371223646831087387299697265999697159713185532565689110113031331245745198299271208999912884451459425250883244452671410776049889485314845918109432605974194100708221403959793053) (136387967834751847874872818649609563782343803884465828874214878861607233391460493627832818143598142942974163934649995145579293416749583519092800551911424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (136387967834751847874872818649609563782343803884465828874214878861607233391460493627832818143598142942974163934649995145579293416749583519092800551911424000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2992673933602 : Int) * 136387967834751847874872818649609563782343803884465828874214878861607233391460493627832818143598142942974163934649995145579293416749583519092800551911424000000000000000000000 ≤ (371223646830956883144095655532471741722838470794696889556547376300325509027045995633692039900943876840201158744226748521425265004556295678519087593164460933859595257904491107 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38483198202088494361545780413836732515813705293467722270866139424566087036228115949774088296875534779925669821105666188141895038595098479384630300255408255097547798486188032 rfl
  have hInt115 : (371223646830956883144095655532471741722838470794696889556547376300325509027045995633692039900943876840201158744226748521425265004556295678519087593164460933859595257904491107 : Int) * 1099511627776 < ((2992673933602 : Int)+1) * 136387967834751847874872818649609563782343803884465828874214878861607233391460493627832818143598142942974163934649995145579293416749583519092800551911424000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97904769632663353513327038235772831266530098590998106603348739437041146355232377678058729846722608163048494113544328957437398378154485039708170251656015744902452201513811967 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G037082F01LogY * q11EdgeS001G037082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G037082F01LogY) * q11EdgeS001G037082F01LogP6) / ((1 : Rat) - (q11EdgeS001G037082F01LogY ^ 2))))) + ((q11EdgeS001G037082F01LogK : Rat) * L2.lo))) = N3.frac (2992673933602) 1099511627776 := root129_rdn_cert (2992673933602 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (136387967834751847874872818649609563782343803884465828874214878861607233391460493627832818143598142942974163934649995145579293416749583519092800551911424000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2992673933604 : Int)-1) * 136387967834751847874872818649609563782343803884465828874214878861607233391460493627832818143598142942974163934649995145579293416749583519092800551911424000000000000000000000 < (371223646831087387299697265999697159713185532565689110113031331245745198299271208999912884451459425250883244452671410776049889485314845918109432605974194100708221403959793053 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45586066924395759872772194652719711735947664101483746661299047747427987607160827560750963179667195571688250687322717734134966783700559408165115406292318293636111760126640127 rfl
  have hInt119 : (371223646831087387299697265999697159713185532565689110113031331245745198299271208999912884451459425250883244452671410776049889485314845918109432605974194100708221403959793053 : Int) * 1099511627776 ≤ (2992673933604 : Int) * 136387967834751847874872818649609563782343803884465828874214878861607233391460493627832818143598142942974163934649995145579293416749583519092800551911424000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90801900910356088002100623996889852046396139782982082212915831114179245784299666067081854963930947371285913247327277411444326633049024110927685145619105706363888239873359872 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G037082F01LogY * q11EdgeS001G037082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G037082F01LogY) * q11EdgeS001G037082F01LogP6) / ((1 : Rat) - (q11EdgeS001G037082F01LogY ^ 2))))) + ((q11EdgeS001G037082F01LogUp - q11EdgeS001G037082F01LogDown) / q11EdgeS001G037082F01LogDown)) + ((q11EdgeS001G037082F01LogK : Rat) * L2.hi))) = N3.frac (2992673933604) 1099511627776 := root129_rup_cert (2992673933604 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G037082F01LogPositive.lo = N3.frac (1496336966801) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G037082F01LogPositive.hi = N3.frac (748168483401) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2992673933602 : Int) * 549755813888 = (1496336966801 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G037082F01LogY * q11EdgeS001G037082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G037082F01LogY) * q11EdgeS001G037082F01LogP6) / ((1 : Rat) - (q11EdgeS001G037082F01LogY ^ 2))))) + ((q11EdgeS001G037082F01LogK : Rat) * L2.lo))) = q11EdgeS001G037082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2992673933604 : Int) * 274877906944 = (748168483401 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G037082F01LogY * q11EdgeS001G037082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G037082F01LogY) * q11EdgeS001G037082F01LogP6) / ((1 : Rat) - (q11EdgeS001G037082F01LogY ^ 2))))) + ((q11EdgeS001G037082F01LogUp - q11EdgeS001G037082F01LogDown) / q11EdgeS001G037082F01LogDown)) + ((q11EdgeS001G037082F01LogK : Rat) * L2.hi))) = q11EdgeS001G037082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G037082F01LogValue : QI := ⟨((1496336966801 : Rat) / 549755813888), ((748168483401 : Rat) / 274877906944)⟩
theorem q11EdgeS001G037082F01LogValue_exact : logI q11EdgeS001G037082F01LogArgument = q11EdgeS001G037082F01LogValue := by
  refine q11LogI082_exact q11EdgeS001G037082F01LogArgument q11EdgeS001G037082F01LogK q11EdgeS001G037082F01LogPositive q11EdgeS001G037082F01LogValue q11EdgeS001G037082F01LogK_exact q11EdgeS001G037082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082F01LogArgument = N3.frac (93480871638483822234611421939950148884521) (6146825361834258508822600571388025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6146825361834258508822600571388025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6146825361834258508822600571388024999999 rfl
  have hInt7 : (0 : Int) * 6146825361834258508822600571388025000000 < (93480871638483822234611421939950148884521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93480871638483822234611421939950148884520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G037082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G037082F01LogPositive.lo = N3.frac (1496336966801) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G037082F01LogPositive.hi = N3.frac (748168483401) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G037082F01LogValue.lo = N3.frac (1496336966801) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G037082F01LogValue.hi = N3.frac (748168483401) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1496336966801 : Int) * 549755813888 = (1496336966801 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G037082F01LogPositive.lo = q11EdgeS001G037082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (748168483401 : Int) * 274877906944 = (748168483401 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G037082F01LogPositive.hi = q11EdgeS001G037082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G037082F01AtanMagnitude : Rat := ((305560979321033376461 : Rat) / 10647044418750000000)
def q11EdgeS001G037082F01AtanReduced : Rat := ((10647044418750000000 : Rat) / 305560979321033376461)
def q11EdgeS001G037082F01AtanRatio : Rat := ((10647044418750000000 : Rat) / 305560979321033376461)
def q11EdgeS001G037082F01AtanDown : Rat := ((9577915647 : Rat) / 274877906944)
def q11EdgeS001G037082F01AtanUp : Rat := ((38311662589 : Rat) / 1099511627776)
def q11EdgeS001G037082F01AtanIndex : Nat := 0
theorem q11EdgeS001G037082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G037082F01AtanArgument = q11EdgeS001G037082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G037082F01AtanArgument = N3.frac (305560979321033376461) (10647044418750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10647044418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10647044418749999999 rfl
  have hInt5 : (0 : Int) * 10647044418750000000 ≤ (305560979321033376461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 305560979321033376461 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G037082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G037082F01AtanMagnitude = N3.frac (305560979321033376461) (10647044418750000000) := rfl
  have hInt8 : (10647044418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10647044418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (305560979321033376461 : Int) * 10647044418750000000 = (305560979321033376461 : Int) * 10647044418750000000 := rfl
  have hBridge11 : q11EdgeS001G037082F01AtanArgument = q11EdgeS001G037082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G037082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G037082F01AtanMagnitude = q11EdgeS001G037082F01AtanReduced := by
  have hBridge1 : q11EdgeS001G037082F01AtanMagnitude = N3.frac (305560979321033376461) (10647044418750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10647044418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10647044418749999999 rfl
  have hInt5 : (1 : Int) * 10647044418750000000 < (305560979321033376461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 294913934902283376460 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G037082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (10647044418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (305560979321033376461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (305560979321033376461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 10647044418750000000 * (305560979321033376461 : Int) = (10647044418750000000 : Int) * 1 * (305560979321033376461 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G037082F01AtanMagnitude) = N3.frac (10647044418750000000) (305560979321033376461) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G037082F01AtanReduced = N3.frac (10647044418750000000) (305560979321033376461) := rfl
  have hInt14 : (305560979321033376461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (305560979321033376461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (10647044418750000000 : Int) * 305560979321033376461 = (10647044418750000000 : Int) * 305560979321033376461 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G037082F01AtanMagnitude) = q11EdgeS001G037082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G037082F01AtanIndex_exact : atIdx q11EdgeS001G037082F01AtanReduced = q11EdgeS001G037082F01AtanIndex := by
  have hBridge1 : q11EdgeS001G037082F01AtanReduced = N3.frac (10647044418750000000) (305560979321033376461) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (305560979321033376461 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 305560979321033376460 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (10647044418750000000 : Int) * 8 < (1 : Int) * 305560979321033376461 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 220384623971033376460 rfl
  have hBridge13 : q11EdgeS001G037082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G037082F01AtanIndex]
theorem q11EdgeS001G037082F01AtanRatio_exact : (q11EdgeS001G037082F01AtanReduced - (q11EdgeS001G037082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G037082F01AtanReduced * ((q11EdgeS001G037082F01AtanIndex : Rat) / 4)) = q11EdgeS001G037082F01AtanRatio := by
  have hBridge1 : q11EdgeS001G037082F01AtanReduced = N3.frac (10647044418750000000) (305560979321033376461) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G037082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G037082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G037082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G037082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (305560979321033376461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (305560979321033376461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((10647044418750000000 : Int) * 1 - (0 : Int) * 305560979321033376461) * (305560979321033376461 : Int) = (10647044418750000000 : Int) * 305560979321033376461 * 1 := rfl
  have hBridge16 : (q11EdgeS001G037082F01AtanReduced - ((q11EdgeS001G037082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (10647044418750000000) (305560979321033376461) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (305560979321033376461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10647044418750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 305560979321033376461 * 1 := rfl
  have hBridge22 : (q11EdgeS001G037082F01AtanReduced * ((q11EdgeS001G037082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G037082F01AtanReduced * ((q11EdgeS001G037082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (305560979321033376461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (305560979321033376461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (10647044418750000000 : Int) * 1 * (305560979321033376461 : Int) = (10647044418750000000 : Int) * 305560979321033376461 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G037082F01AtanReduced - ((q11EdgeS001G037082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G037082F01AtanReduced * ((q11EdgeS001G037082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (10647044418750000000) (305560979321033376461) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G037082F01AtanRatio = N3.frac (10647044418750000000) (305560979321033376461) := rfl
  have hInt35 : (305560979321033376461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (305560979321033376461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (10647044418750000000 : Int) * 305560979321033376461 = (10647044418750000000 : Int) * 305560979321033376461 := rfl
  have hBridge38 : ((q11EdgeS001G037082F01AtanReduced - ((q11EdgeS001G037082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G037082F01AtanReduced * ((q11EdgeS001G037082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G037082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G037082F01AtanDown_exact : rdn q11EdgeS001G037082F01AtanRatio = q11EdgeS001G037082F01AtanDown := by
  have hBridge1 : q11EdgeS001G037082F01AtanRatio = N3.frac (10647044418750000000) (305560979321033376461) := rfl
  have hInt2 : 0 < (305560979321033376461 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (38311662588 : Int) * 305560979321033376461 ≤ (10647044418750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56912224739786458932 rfl
  have hInt4 : (10647044418750000000 : Int) * 1099511627776 < ((38311662588 : Int)+1) * 305560979321033376461 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 248648754581246917528 rfl
  have hBridge5 : (rdn q11EdgeS001G037082F01AtanRatio) = N3.frac (38311662588) 1099511627776 := root129_rdn_cert (38311662588 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G037082F01AtanDown = N3.frac (9577915647) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38311662588 : Int) * 274877906944 = (9577915647 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G037082F01AtanRatio) = q11EdgeS001G037082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G037082F01AtanUp_exact : rup q11EdgeS001G037082F01AtanRatio = q11EdgeS001G037082F01AtanUp := by
  have hBridge1 : q11EdgeS001G037082F01AtanRatio = N3.frac (10647044418750000000) (305560979321033376461) := rfl
  have hInt2 : 0 < (305560979321033376461 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((38311662589 : Int)-1) * 305560979321033376461 < (10647044418750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56912224739786458931 rfl
  have hInt4 : (10647044418750000000 : Int) * 1099511627776 ≤ (38311662589 : Int) * 305560979321033376461 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 248648754581246917529 rfl
  have hBridge5 : (rup q11EdgeS001G037082F01AtanRatio) = N3.frac (38311662589) 1099511627776 := root129_rup_cert (38311662589 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G037082F01AtanUp = N3.frac (38311662589) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38311662589 : Int) * 1099511627776 = (38311662589 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G037082F01AtanRatio) = q11EdgeS001G037082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G037082F01AtanH0 : Rat := ((947727345981321445880975951074865030279614549692288423149834078905934023373780014722801891068215642215492357618734557 : Rat) / (385 * 2 ^ 380))
def q11EdgeS001G037082F01AtanH1 : Rat := ((12539008548852519374775117667912045519952116526794528999129256170724888554803040911152247249001 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS001G037082F01AtanH2 : Rat := ((33185876721976291570318923076329803421316251134416108641730074232740317 : Rat) / (385 * 2 ^ 228))
def q11EdgeS001G037082F01AtanH3 : Rat := ((62739655311452194656901125620954590880355513351 : Rat) / (77 * 2 ^ 152))
def q11EdgeS001G037082F01AtanH4 : Rat := ((830310872771788130753015 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G037082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G037082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G037082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G037082F01AtanP1 : Rat := ((91736468141047428609 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G037082F01AtanP2 : Rat := ((8415579586993409862038003141210951674881 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G037082F01AtanP3 : Rat := ((772015548670670021019544372416879736877136712479726826070529 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G037082F01AtanP4 : Rat := ((70821979785020170907983054336751884904055425429738305686377878211577099126364161 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G037082F01AtanP5 : Rat := ((6496958292234407925530392132474419078185342936112516760852759077316242304382851298248513268383682049 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G037082F01AtanP6 : Rat := ((596008007389275672058948411857823079349500105776806685282945441625626449954703095614119059786225201972999582626882339841 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G037082F01AtanH6_exact : hsum (-q11EdgeS001G037082F01AtanDown ^ 2) 6 0 = q11EdgeS001G037082F01AtanH6 := by
  have hBridge1 : q11EdgeS001G037082F01AtanDown = N3.frac (9577915647) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9577915647 : Int) * (9577915647 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (91736468141047428609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G037082F01AtanDown * q11EdgeS001G037082F01AtanDown) = N3.frac (91736468141047428609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F01AtanDown ^ 2) = (q11EdgeS001G037082F01AtanDown * q11EdgeS001G037082F01AtanDown) := pow_two q11EdgeS001G037082F01AtanDown
  have hBridge8 : (q11EdgeS001G037082F01AtanDown ^ 2) = N3.frac (91736468141047428609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082F01AtanDown ^ 2)) = N3.frac (-91736468141047428609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (91736468141047428609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G037082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G037082F01AtanH5_exact : hsum (-q11EdgeS001G037082F01AtanDown ^ 2) 5 1 = q11EdgeS001G037082F01AtanH5 := by
  have hBridge1 : q11EdgeS001G037082F01AtanDown = N3.frac (9577915647) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9577915647 : Int) * (9577915647 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (91736468141047428609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G037082F01AtanDown * q11EdgeS001G037082F01AtanDown) = N3.frac (91736468141047428609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F01AtanDown ^ 2) = (q11EdgeS001G037082F01AtanDown * q11EdgeS001G037082F01AtanDown) := pow_two q11EdgeS001G037082F01AtanDown
  have hBridge8 : (q11EdgeS001G037082F01AtanDown ^ 2) = N3.frac (91736468141047428609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082F01AtanDown ^ 2)) = N3.frac (-91736468141047428609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (91736468141047428609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-91736468141047428609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G037082F01AtanDown ^ 2)) * q11EdgeS001G037082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G037082F01AtanDown ^ 2)) * q11EdgeS001G037082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G037082F01AtanDown ^ 2)) * q11EdgeS001G037082F01AtanH6)) = q11EdgeS001G037082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082F01AtanDown ^ 2) 5 0 q11EdgeS001G037082F01AtanH6 q11EdgeS001G037082F01AtanH5 q11EdgeS001G037082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c2be1843f94760f6 : q11EdgeS001G037082F01AtanH4 = N3.frac (830310872771788130753015) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G037082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F01AtanH4_exact : hsum (-q11EdgeS001G037082F01AtanDown ^ 2) 4 2 = q11EdgeS001G037082F01AtanH4 := by
  have hBridge1 : q11EdgeS001G037082F01AtanDown = N3.frac (9577915647) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9577915647 : Int) * (9577915647 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (91736468141047428609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G037082F01AtanDown * q11EdgeS001G037082F01AtanDown) = N3.frac (91736468141047428609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F01AtanDown ^ 2) = (q11EdgeS001G037082F01AtanDown * q11EdgeS001G037082F01AtanDown) := pow_two q11EdgeS001G037082F01AtanDown
  have hBridge8 : (q11EdgeS001G037082F01AtanDown ^ 2) = N3.frac (91736468141047428609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082F01AtanDown ^ 2)) = N3.frac (-91736468141047428609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (91736468141047428609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082F01AtanH4 = N3.frac (830310872771788130753015) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c2be1843f94760f6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-91736468141047428609 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-91736468141047428609 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G037082F01AtanDown ^ 2)) * q11EdgeS001G037082F01AtanH5) = N3.frac (-91736468141047428609) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-91736468141047428609 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830310872771788130753015 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G037082F01AtanDown ^ 2)) * q11EdgeS001G037082F01AtanH5)) = N3.frac (830310872771788130753015) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830310872771788130753015 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830310872771788130753015 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G037082F01AtanDown ^ 2)) * q11EdgeS001G037082F01AtanH5)) = q11EdgeS001G037082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082F01AtanDown ^ 2) 4 1 q11EdgeS001G037082F01AtanH5 q11EdgeS001G037082F01AtanH4 q11EdgeS001G037082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a8a37f7e732a1ebb : q11EdgeS001G037082F01AtanH3 = N3.frac (62739655311452194656901125620954590880355513351) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G037082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F01AtanH3_exact : hsum (-q11EdgeS001G037082F01AtanDown ^ 2) 3 3 = q11EdgeS001G037082F01AtanH3 := by
  have hBridge1 : q11EdgeS001G037082F01AtanDown = N3.frac (9577915647) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9577915647 : Int) * (9577915647 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (91736468141047428609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G037082F01AtanDown * q11EdgeS001G037082F01AtanDown) = N3.frac (91736468141047428609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F01AtanDown ^ 2) = (q11EdgeS001G037082F01AtanDown * q11EdgeS001G037082F01AtanDown) := pow_two q11EdgeS001G037082F01AtanDown
  have hBridge8 : (q11EdgeS001G037082F01AtanDown ^ 2) = N3.frac (91736468141047428609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082F01AtanDown ^ 2)) = N3.frac (-91736468141047428609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (91736468141047428609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082F01AtanH3 = N3.frac (62739655311452194656901125620954590880355513351) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a8a37f7e732a1ebb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082F01AtanH4 = N3.frac (830310872771788130753015) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c2be1843f94760f6
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-91736468141047428609 : Int) * (830310872771788130753015 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-8463309658577158523351004974742160069334015 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082F01AtanDown ^ 2)) * q11EdgeS001G037082F01AtanH4) = N3.frac (-8463309658577158523351004974742160069334015) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-8463309658577158523351004974742160069334015 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62739655311452194656901125620954590880355513351 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G037082F01AtanDown ^ 2)) * q11EdgeS001G037082F01AtanH4)) = N3.frac (62739655311452194656901125620954590880355513351) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62739655311452194656901125620954590880355513351 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62739655311452194656901125620954590880355513351 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G037082F01AtanDown ^ 2)) * q11EdgeS001G037082F01AtanH4)) = q11EdgeS001G037082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082F01AtanDown ^ 2) 3 2 q11EdgeS001G037082F01AtanH4 q11EdgeS001G037082F01AtanH3 q11EdgeS001G037082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3f90f4ff35f06e97 : q11EdgeS001G037082F01AtanH2 = N3.frac (33185876721976291570318923076329803421316251134416108641730074232740317) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G037082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F01AtanH2_exact : hsum (-q11EdgeS001G037082F01AtanDown ^ 2) 2 4 = q11EdgeS001G037082F01AtanH2 := by
  have hBridge1 : q11EdgeS001G037082F01AtanDown = N3.frac (9577915647) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9577915647 : Int) * (9577915647 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (91736468141047428609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G037082F01AtanDown * q11EdgeS001G037082F01AtanDown) = N3.frac (91736468141047428609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F01AtanDown ^ 2) = (q11EdgeS001G037082F01AtanDown * q11EdgeS001G037082F01AtanDown) := pow_two q11EdgeS001G037082F01AtanDown
  have hBridge8 : (q11EdgeS001G037082F01AtanDown ^ 2) = N3.frac (91736468141047428609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082F01AtanDown ^ 2)) = N3.frac (-91736468141047428609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (91736468141047428609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082F01AtanH2 = N3.frac (33185876721976291570318923076329803421316251134416108641730074232740317) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_3f90f4ff35f06e97
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082F01AtanH3 = N3.frac (62739655311452194656901125620954590880355513351) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a8a37f7e732a1ebb
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-91736468141047428609 : Int) * (62739655311452194656901125620954590880355513351 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-5755514390659331342167902175676313720942158830775330997914718858759 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082F01AtanDown ^ 2)) * q11EdgeS001G037082F01AtanH3) = N3.frac (-5755514390659331342167902175676313720942158830775330997914718858759) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-5755514390659331342167902175676313720942158830775330997914718858759 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33185876721976291570318923076329803421316251134416108641730074232740317 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G037082F01AtanDown ^ 2)) * q11EdgeS001G037082F01AtanH3)) = N3.frac (33185876721976291570318923076329803421316251134416108641730074232740317) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33185876721976291570318923076329803421316251134416108641730074232740317 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33185876721976291570318923076329803421316251134416108641730074232740317 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G037082F01AtanDown ^ 2)) * q11EdgeS001G037082F01AtanH3)) = q11EdgeS001G037082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082F01AtanDown ^ 2) 2 3 q11EdgeS001G037082F01AtanH3 q11EdgeS001G037082F01AtanH2 q11EdgeS001G037082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cbb0572a93603783 : q11EdgeS001G037082F01AtanH1 = N3.frac (12539008548852519374775117667912045519952116526794528999129256170724888554803040911152247249001) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G037082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F01AtanH1_exact : hsum (-q11EdgeS001G037082F01AtanDown ^ 2) 1 5 = q11EdgeS001G037082F01AtanH1 := by
  have hBridge1 : q11EdgeS001G037082F01AtanDown = N3.frac (9577915647) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9577915647 : Int) * (9577915647 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (91736468141047428609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G037082F01AtanDown * q11EdgeS001G037082F01AtanDown) = N3.frac (91736468141047428609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F01AtanDown ^ 2) = (q11EdgeS001G037082F01AtanDown * q11EdgeS001G037082F01AtanDown) := pow_two q11EdgeS001G037082F01AtanDown
  have hBridge8 : (q11EdgeS001G037082F01AtanDown ^ 2) = N3.frac (91736468141047428609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082F01AtanDown ^ 2)) = N3.frac (-91736468141047428609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (91736468141047428609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082F01AtanH1 = N3.frac (12539008548852519374775117667912045519952116526794528999129256170724888554803040911152247249001) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_cbb0572a93603783
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082F01AtanH2 = N3.frac (33185876721976291570318923076329803421316251134416108641730074232740317) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_3f90f4ff35f06e97
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-91736468141047428609 : Int) * (33185876721976291570318923076329803421316251134416108641730074232740317 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-3044355122638305546169257563241317374976259395879434929789665766033417246371066312493529053 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082F01AtanDown ^ 2)) * q11EdgeS001G037082F01AtanH2) = N3.frac (-3044355122638305546169257563241317374976259395879434929789665766033417246371066312493529053) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-3044355122638305546169257563241317374976259395879434929789665766033417246371066312493529053 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12539008548852519374775117667912045519952116526794528999129256170724888554803040911152247249001 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G037082F01AtanDown ^ 2)) * q11EdgeS001G037082F01AtanH2)) = N3.frac (12539008548852519374775117667912045519952116526794528999129256170724888554803040911152247249001) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12539008548852519374775117667912045519952116526794528999129256170724888554803040911152247249001 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12539008548852519374775117667912045519952116526794528999129256170724888554803040911152247249001 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G037082F01AtanDown ^ 2)) * q11EdgeS001G037082F01AtanH2)) = q11EdgeS001G037082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082F01AtanDown ^ 2) 1 4 q11EdgeS001G037082F01AtanH2 q11EdgeS001G037082F01AtanH1 q11EdgeS001G037082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ead5f19878e53742 : q11EdgeS001G037082F01AtanH0 = N3.frac (947727345981321445880975951074865030279614549692288423149834078905934023373780014722801891068215642215492357618734557) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G037082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F01AtanH0_exact : hsum (-q11EdgeS001G037082F01AtanDown ^ 2) 0 6 = q11EdgeS001G037082F01AtanH0 := by
  have hBridge1 : q11EdgeS001G037082F01AtanDown = N3.frac (9577915647) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9577915647 : Int) * (9577915647 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (91736468141047428609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G037082F01AtanDown * q11EdgeS001G037082F01AtanDown) = N3.frac (91736468141047428609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F01AtanDown ^ 2) = (q11EdgeS001G037082F01AtanDown * q11EdgeS001G037082F01AtanDown) := pow_two q11EdgeS001G037082F01AtanDown
  have hBridge8 : (q11EdgeS001G037082F01AtanDown ^ 2) = N3.frac (91736468141047428609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082F01AtanDown ^ 2)) = N3.frac (-91736468141047428609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (91736468141047428609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082F01AtanH0 = N3.frac (947727345981321445880975951074865030279614549692288423149834078905934023373780014722801891068215642215492357618734557) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ead5f19878e53742
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082F01AtanH1 = N3.frac (12539008548852519374775117667912045519952116526794528999129256170724888554803040911152247249001) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_cbb0572a93603783
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-91736468141047428609 : Int) * (12539008548852519374775117667912045519952116526794528999129256170724888554803040911152247249001 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-383428119420710164488451334840676905116676503286387297671731133728656752871615614353890689952640391417128398023203 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082F01AtanDown ^ 2)) * q11EdgeS001G037082F01AtanH1) = N3.frac (-383428119420710164488451334840676905116676503286387297671731133728656752871615614353890689952640391417128398023203) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-383428119420710164488451334840676905116676503286387297671731133728656752871615614353890689952640391417128398023203 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (947727345981321445880975951074865030279614549692288423149834078905934023373780014722801891068215642215492357618734557 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G037082F01AtanDown ^ 2)) * q11EdgeS001G037082F01AtanH1)) = N3.frac (947727345981321445880975951074865030279614549692288423149834078905934023373780014722801891068215642215492357618734557) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (947727345981321445880975951074865030279614549692288423149834078905934023373780014722801891068215642215492357618734557 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (947727345981321445880975951074865030279614549692288423149834078905934023373780014722801891068215642215492357618734557 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G037082F01AtanDown ^ 2)) * q11EdgeS001G037082F01AtanH1)) = q11EdgeS001G037082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082F01AtanDown ^ 2) 0 5 q11EdgeS001G037082F01AtanH1 q11EdgeS001G037082F01AtanH0 q11EdgeS001G037082F01AtanH1_exact hBridge33
theorem q11EdgeS001G037082F01AtanP0_exact : (q11EdgeS001G037082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G037082F01AtanP0 := by
  have hBridge1 : q11EdgeS001G037082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G037082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_994f6b8ed6b61cdb : q11EdgeS001G037082F01AtanP1 = N3.frac (91736468141047428609) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G037082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F01AtanP1_exact : (q11EdgeS001G037082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G037082F01AtanP1 := by
  have hBridge1 : q11EdgeS001G037082F01AtanP1 = N3.frac (91736468141047428609) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_994f6b8ed6b61cdb
  have hBridge2 : q11EdgeS001G037082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G037082F01AtanDown = N3.frac (9577915647) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9577915647 : Int) * (9577915647 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (91736468141047428609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G037082F01AtanDown * q11EdgeS001G037082F01AtanDown) = N3.frac (91736468141047428609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082F01AtanDown ^ 2) = (q11EdgeS001G037082F01AtanDown * q11EdgeS001G037082F01AtanDown) := pow_two q11EdgeS001G037082F01AtanDown
  have hBridge10 : (q11EdgeS001G037082F01AtanDown ^ 2) = N3.frac (91736468141047428609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (91736468141047428609 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (91736468141047428609 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082F01AtanP0 * (q11EdgeS001G037082F01AtanDown ^ 2)) = N3.frac (91736468141047428609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (91736468141047428609 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (91736468141047428609 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082F01AtanP0 * (q11EdgeS001G037082F01AtanDown ^ 2)) = q11EdgeS001G037082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082F01AtanDown ^ 2) 0 q11EdgeS001G037082F01AtanP0 q11EdgeS001G037082F01AtanP1 q11EdgeS001G037082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f139ccc1628f6a1e : q11EdgeS001G037082F01AtanP2 = N3.frac (8415579586993409862038003141210951674881) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G037082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F01AtanP2_exact : (q11EdgeS001G037082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G037082F01AtanP2 := by
  have hBridge1 : q11EdgeS001G037082F01AtanP2 = N3.frac (8415579586993409862038003141210951674881) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f139ccc1628f6a1e
  have hBridge2 : q11EdgeS001G037082F01AtanP1 = N3.frac (91736468141047428609) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_994f6b8ed6b61cdb
  have hBridge3 : q11EdgeS001G037082F01AtanDown = N3.frac (9577915647) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9577915647 : Int) * (9577915647 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (91736468141047428609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G037082F01AtanDown * q11EdgeS001G037082F01AtanDown) = N3.frac (91736468141047428609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082F01AtanDown ^ 2) = (q11EdgeS001G037082F01AtanDown * q11EdgeS001G037082F01AtanDown) := pow_two q11EdgeS001G037082F01AtanDown
  have hBridge10 : (q11EdgeS001G037082F01AtanDown ^ 2) = N3.frac (91736468141047428609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (91736468141047428609 : Int) * (91736468141047428609 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (8415579586993409862038003141210951674881 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082F01AtanP1 * (q11EdgeS001G037082F01AtanDown ^ 2)) = N3.frac (8415579586993409862038003141210951674881) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8415579586993409862038003141210951674881 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (8415579586993409862038003141210951674881 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082F01AtanP1 * (q11EdgeS001G037082F01AtanDown ^ 2)) = q11EdgeS001G037082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082F01AtanDown ^ 2) 1 q11EdgeS001G037082F01AtanP1 q11EdgeS001G037082F01AtanP2 q11EdgeS001G037082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a87c2efda15a4e23 : q11EdgeS001G037082F01AtanP3 = N3.frac (772015548670670021019544372416879736877136712479726826070529) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G037082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F01AtanP3_exact : (q11EdgeS001G037082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G037082F01AtanP3 := by
  have hBridge1 : q11EdgeS001G037082F01AtanP3 = N3.frac (772015548670670021019544372416879736877136712479726826070529) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a87c2efda15a4e23
  have hBridge2 : q11EdgeS001G037082F01AtanP2 = N3.frac (8415579586993409862038003141210951674881) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f139ccc1628f6a1e
  have hBridge3 : q11EdgeS001G037082F01AtanDown = N3.frac (9577915647) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9577915647 : Int) * (9577915647 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (91736468141047428609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G037082F01AtanDown * q11EdgeS001G037082F01AtanDown) = N3.frac (91736468141047428609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082F01AtanDown ^ 2) = (q11EdgeS001G037082F01AtanDown * q11EdgeS001G037082F01AtanDown) := pow_two q11EdgeS001G037082F01AtanDown
  have hBridge10 : (q11EdgeS001G037082F01AtanDown ^ 2) = N3.frac (91736468141047428609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8415579586993409862038003141210951674881 : Int) * (91736468141047428609 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (772015548670670021019544372416879736877136712479726826070529 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082F01AtanP2 * (q11EdgeS001G037082F01AtanDown ^ 2)) = N3.frac (772015548670670021019544372416879736877136712479726826070529) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (772015548670670021019544372416879736877136712479726826070529 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (772015548670670021019544372416879736877136712479726826070529 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082F01AtanP2 * (q11EdgeS001G037082F01AtanDown ^ 2)) = q11EdgeS001G037082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082F01AtanDown ^ 2) 2 q11EdgeS001G037082F01AtanP2 q11EdgeS001G037082F01AtanP3 q11EdgeS001G037082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6416ceca1f3f5343 : q11EdgeS001G037082F01AtanP4 = N3.frac (70821979785020170907983054336751884904055425429738305686377878211577099126364161) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G037082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F01AtanP4_exact : (q11EdgeS001G037082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G037082F01AtanP4 := by
  have hBridge1 : q11EdgeS001G037082F01AtanP4 = N3.frac (70821979785020170907983054336751884904055425429738305686377878211577099126364161) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_6416ceca1f3f5343
  have hBridge2 : q11EdgeS001G037082F01AtanP3 = N3.frac (772015548670670021019544372416879736877136712479726826070529) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a87c2efda15a4e23
  have hBridge3 : q11EdgeS001G037082F01AtanDown = N3.frac (9577915647) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9577915647 : Int) * (9577915647 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (91736468141047428609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G037082F01AtanDown * q11EdgeS001G037082F01AtanDown) = N3.frac (91736468141047428609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082F01AtanDown ^ 2) = (q11EdgeS001G037082F01AtanDown * q11EdgeS001G037082F01AtanDown) := pow_two q11EdgeS001G037082F01AtanDown
  have hBridge10 : (q11EdgeS001G037082F01AtanDown ^ 2) = N3.frac (91736468141047428609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (772015548670670021019544372416879736877136712479726826070529 : Int) * (91736468141047428609 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (70821979785020170907983054336751884904055425429738305686377878211577099126364161 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082F01AtanP3 * (q11EdgeS001G037082F01AtanDown ^ 2)) = N3.frac (70821979785020170907983054336751884904055425429738305686377878211577099126364161) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (70821979785020170907983054336751884904055425429738305686377878211577099126364161 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (70821979785020170907983054336751884904055425429738305686377878211577099126364161 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082F01AtanP3 * (q11EdgeS001G037082F01AtanDown ^ 2)) = q11EdgeS001G037082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082F01AtanDown ^ 2) 3 q11EdgeS001G037082F01AtanP3 q11EdgeS001G037082F01AtanP4 q11EdgeS001G037082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_26a4ba8ca62d4fc9 : q11EdgeS001G037082F01AtanP5 = N3.frac (6496958292234407925530392132474419078185342936112516760852759077316242304382851298248513268383682049) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G037082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F01AtanP5_exact : (q11EdgeS001G037082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G037082F01AtanP5 := by
  have hBridge1 : q11EdgeS001G037082F01AtanP5 = N3.frac (6496958292234407925530392132474419078185342936112516760852759077316242304382851298248513268383682049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_26a4ba8ca62d4fc9
  have hBridge2 : q11EdgeS001G037082F01AtanP4 = N3.frac (70821979785020170907983054336751884904055425429738305686377878211577099126364161) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_6416ceca1f3f5343
  have hBridge3 : q11EdgeS001G037082F01AtanDown = N3.frac (9577915647) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9577915647 : Int) * (9577915647 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (91736468141047428609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G037082F01AtanDown * q11EdgeS001G037082F01AtanDown) = N3.frac (91736468141047428609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082F01AtanDown ^ 2) = (q11EdgeS001G037082F01AtanDown * q11EdgeS001G037082F01AtanDown) := pow_two q11EdgeS001G037082F01AtanDown
  have hBridge10 : (q11EdgeS001G037082F01AtanDown ^ 2) = N3.frac (91736468141047428609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (70821979785020170907983054336751884904055425429738305686377878211577099126364161 : Int) * (91736468141047428609 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (6496958292234407925530392132474419078185342936112516760852759077316242304382851298248513268383682049 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082F01AtanP4 * (q11EdgeS001G037082F01AtanDown ^ 2)) = N3.frac (6496958292234407925530392132474419078185342936112516760852759077316242304382851298248513268383682049) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6496958292234407925530392132474419078185342936112516760852759077316242304382851298248513268383682049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (6496958292234407925530392132474419078185342936112516760852759077316242304382851298248513268383682049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082F01AtanP4 * (q11EdgeS001G037082F01AtanDown ^ 2)) = q11EdgeS001G037082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082F01AtanDown ^ 2) 4 q11EdgeS001G037082F01AtanP4 q11EdgeS001G037082F01AtanP5 q11EdgeS001G037082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_840ee1daad8ce419 : q11EdgeS001G037082F01AtanP6 = N3.frac (596008007389275672058948411857823079349500105776806685282945441625626449954703095614119059786225201972999582626882339841) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G037082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F01AtanP6_exact : (q11EdgeS001G037082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G037082F01AtanP6 := by
  have hBridge1 : q11EdgeS001G037082F01AtanP6 = N3.frac (596008007389275672058948411857823079349500105776806685282945441625626449954703095614119059786225201972999582626882339841) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_840ee1daad8ce419
  have hBridge2 : q11EdgeS001G037082F01AtanP5 = N3.frac (6496958292234407925530392132474419078185342936112516760852759077316242304382851298248513268383682049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_26a4ba8ca62d4fc9
  have hBridge3 : q11EdgeS001G037082F01AtanDown = N3.frac (9577915647) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9577915647 : Int) * (9577915647 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (91736468141047428609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G037082F01AtanDown * q11EdgeS001G037082F01AtanDown) = N3.frac (91736468141047428609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082F01AtanDown ^ 2) = (q11EdgeS001G037082F01AtanDown * q11EdgeS001G037082F01AtanDown) := pow_two q11EdgeS001G037082F01AtanDown
  have hBridge10 : (q11EdgeS001G037082F01AtanDown ^ 2) = N3.frac (91736468141047428609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6496958292234407925530392132474419078185342936112516760852759077316242304382851298248513268383682049 : Int) * (91736468141047428609 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (596008007389275672058948411857823079349500105776806685282945441625626449954703095614119059786225201972999582626882339841 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082F01AtanP5 * (q11EdgeS001G037082F01AtanDown ^ 2)) = N3.frac (596008007389275672058948411857823079349500105776806685282945441625626449954703095614119059786225201972999582626882339841) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (596008007389275672058948411857823079349500105776806685282945441625626449954703095614119059786225201972999582626882339841 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (596008007389275672058948411857823079349500105776806685282945441625626449954703095614119059786225201972999582626882339841 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082F01AtanP5 * (q11EdgeS001G037082F01AtanDown ^ 2)) = q11EdgeS001G037082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082F01AtanDown ^ 2) 5 q11EdgeS001G037082F01AtanP5 q11EdgeS001G037082F01AtanP6 q11EdgeS001G037082F01AtanP5_exact hBridge19
def q11EdgeS001G037082F01AtanSeries : QI := ⟨((8916151571021831370763354907970762732882299862214830640345323866849988158205772598375257876032662830628744932304056484836531605173864494106458007298177 : Rat) / (5005 * 2 ^ 494)), ((8916151571254652355325279810329019146170564353889098929516346314375185616119925356190669271055132527949169850596989360280505327243728306405271605845887 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS001G037082F01AtanShifted : QI := ⟨((8916151571021831370763354907970762732882299862214830640345323866849988158205772598375257876032662830628744932304056484836531605173864494106458007298177 : Rat) / (5005 * 2 ^ 494)), ((8916151571254652355325279810329019146170564353889098929516346314375185616119925356190669271055132527949169850596989360280505327243728306405271605845887 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS001G037082F01AtanPositive : QI := ⟨((7499523509858790024885281096163871206876307165340554204102238277251391431588660992546884019403693317663936033051367106456912924385896439339770253327784224663669837757 : Rat) / (95462799072265625 * 2 ^ 494)), ((7499523509863230732775636621691327419142850374783129134082029591806750417746830841163839322815315675439046345999356646426212734760503130570344423724146237872881528899 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS001G037082F01AtanValue : QI := ⟨((422203164329 : Rat) / 274877906944), ((844406328659 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_cae53a698c7b79cb : q11EdgeS001G037082F01AtanSeries.lo = N3.frac (8916151571021831370763354907970762732882299862214830640345323866849988158205772598375257876032662830628744932304056484836531605173864494106458007298177) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G037082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_18bb59de2b07984b : q11EdgeS001G037082F01AtanSeries.hi = N3.frac (8916151571254652355325279810329019146170564353889098929516346314375185616119925356190669271055132527949169850596989360280505327243728306405271605845887) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G037082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F01AtanSeries_exact : atser q11EdgeS001G037082F01AtanRatio = q11EdgeS001G037082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G037082F01AtanRatio q11EdgeS001G037082F01AtanDown q11EdgeS001G037082F01AtanUp q11EdgeS001G037082F01AtanH0 q11EdgeS001G037082F01AtanP6 q11EdgeS001G037082F01AtanSeries
    q11EdgeS001G037082F01AtanDown_exact q11EdgeS001G037082F01AtanUp_exact q11EdgeS001G037082F01AtanH0_exact q11EdgeS001G037082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082F01AtanDown = N3.frac (9577915647) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G037082F01AtanUp = N3.frac (38311662589) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G037082F01AtanH0 = N3.frac (947727345981321445880975951074865030279614549692288423149834078905934023373780014722801891068215642215492357618734557) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ead5f19878e53742
  have hBridge7 : q11EdgeS001G037082F01AtanP6 = N3.frac (596008007389275672058948411857823079349500105776806685282945441625626449954703095614119059786225201972999582626882339841) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_840ee1daad8ce419
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (9577915647 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9577915647 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G037082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (9577915647 : Int) * (947727345981321445880975951074865030279614549692288423149834078905934023373780014722801891068215642215492357618734557 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (9077252576164281246240063261430656241928248980626628323323752849806978123621391332549414600143452143945917997845397373829913379 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G037082F01AtanDown * q11EdgeS001G037082F01AtanH0) = N3.frac (9077252576164281246240063261430656241928248980626628323323752849806978123621391332549414600143452143945917997845397373829913379) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (9577915647 : Int) * (596008007389275672058948411857823079349500105776806685282945441625626449954703095614119059786225201972999582626882339841 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (5708514419711035079409842700298844011059299644747831840665727767593412691198213220721808016847414837042927973966485725591085392127 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G037082F01AtanDown * q11EdgeS001G037082F01AtanP6) = N3.frac (5708514419711035079409842700298844011059299644747831840665727767593412691198213220721808016847414837042927973966485725591085392127) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5708514419711035079409842700298844011059299644747831840665727767593412691198213220721808016847414837042927973966485725591085392127 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (5708514419711035079409842700298844011059299644747831840665727767593412691198213220721808016847414837042927973966485725591085392127 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G037082F01AtanDown * q11EdgeS001G037082F01AtanP6) / (13 : Rat)) = N3.frac (5708514419711035079409842700298844011059299644747831840665727767593412691198213220721808016847414837042927973966485725591085392127) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((9077252576164281246240063261430656241928248980626628323323752849806978123621391332549414600143452143945917997845397373829913379 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (5708514419711035079409842700298844011059299644747831840665727767593412691198213220721808016847414837042927973966485725591085392127 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (8916151571021831370763354907970762732882299862214830640345323866849988158205772598375257876032662830628744932304056484836531605173864494106458007298177 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G037082F01AtanDown * q11EdgeS001G037082F01AtanH0) - ((q11EdgeS001G037082F01AtanDown * q11EdgeS001G037082F01AtanP6) / (13 : Rat))) = N3.frac (8916151571021831370763354907970762732882299862214830640345323866849988158205772598375257876032662830628744932304056484836531605173864494106458007298177) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((9077252576164281246240063261430656241928248980626628323323752849806978123621391332549414600143452143945917997845397373829913379 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (5708514419711035079409842700298844011059299644747831840665727767593412691198213220721808016847414837042927973966485725591085392127 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (8916151571021831375158911011148259744027878741444940528860984593305818675518382979422185648255287010584537105276565909359586145128058502811593759235967 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G037082F01AtanDown * q11EdgeS001G037082F01AtanH0) + ((q11EdgeS001G037082F01AtanDown * q11EdgeS001G037082F01AtanP6) / (13 : Rat))) = N3.frac (8916151571021831375158911011148259744027878741444940528860984593305818675518382979422185648255287010584537105276565909359586145128058502811593759235967) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((38311662589 : Int) * 274877906944 - (9577915647 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G037082F01AtanUp - q11EdgeS001G037082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((8916151571021831375158911011148259744027878741444940528860984593305818675518382979422185648255287010584537105276565909359586145128058502811593759235967 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (8916151571254652355325279810329019146170564353889098929516346314375185616119925356190669271055132527949169850596989360280505327243728306405271605845887 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G037082F01AtanDown * q11EdgeS001G037082F01AtanH0) + ((q11EdgeS001G037082F01AtanDown * q11EdgeS001G037082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G037082F01AtanUp - q11EdgeS001G037082F01AtanDown)) = N3.frac (8916151571254652355325279810329019146170564353889098929516346314375185616119925356190669271055132527949169850596989360280505327243728306405271605845887) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G037082F01AtanSeries.lo = N3.frac (8916151571021831370763354907970762732882299862214830640345323866849988158205772598375257876032662830628744932304056484836531605173864494106458007298177) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cae53a698c7b79cb
  have hBridge52 : q11EdgeS001G037082F01AtanSeries.hi = N3.frac (8916151571254652355325279810329019146170564353889098929516346314375185616119925356190669271055132527949169850596989360280505327243728306405271605845887) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_18bb59de2b07984b
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (8916151571021831370763354907970762732882299862214830640345323866849988158205772598375257876032662830628744932304056484836531605173864494106458007298177 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (8916151571021831370763354907970762732882299862214830640345323866849988158205772598375257876032662830628744932304056484836531605173864494106458007298177 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G037082F01AtanDown * q11EdgeS001G037082F01AtanH0) - ((q11EdgeS001G037082F01AtanDown * q11EdgeS001G037082F01AtanP6) / (13 : Rat))) = q11EdgeS001G037082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (8916151571254652355325279810329019146170564353889098929516346314375185616119925356190669271055132527949169850596989360280505327243728306405271605845887 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (8916151571254652355325279810329019146170564353889098929516346314375185616119925356190669271055132527949169850596989360280505327243728306405271605845887 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G037082F01AtanDown * q11EdgeS001G037082F01AtanH0) + ((q11EdgeS001G037082F01AtanDown * q11EdgeS001G037082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G037082F01AtanUp - q11EdgeS001G037082F01AtanDown)) = q11EdgeS001G037082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5f0b513c4f90186f : q11EdgeS001G037082F01AtanShifted.lo = N3.frac (8916151571021831370763354907970762732882299862214830640345323866849988158205772598375257876032662830628744932304056484836531605173864494106458007298177) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G037082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_88e6e642074c06cd : q11EdgeS001G037082F01AtanShifted.hi = N3.frac (8916151571254652355325279810329019146170564353889098929516346314375185616119925356190669271055132527949169850596989360280505327243728306405271605845887) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G037082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F01AtanShifted_exact : atanS q11EdgeS001G037082F01AtanReduced = q11EdgeS001G037082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G037082F01AtanReduced q11EdgeS001G037082F01AtanRatio q11EdgeS001G037082F01AtanIndex q11EdgeS001G037082F01AtanSeries q11EdgeS001G037082F01AtanShifted
    q11EdgeS001G037082F01AtanIndex_exact q11EdgeS001G037082F01AtanRatio_exact q11EdgeS001G037082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082F01AtanSeries.lo = N3.frac (8916151571021831370763354907970762732882299862214830640345323866849988158205772598375257876032662830628744932304056484836531605173864494106458007298177) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cae53a698c7b79cb
  have hBridge5 : q11EdgeS001G037082F01AtanSeries.hi = N3.frac (8916151571254652355325279810329019146170564353889098929516346314375185616119925356190669271055132527949169850596989360280505327243728306405271605845887) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_18bb59de2b07984b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (8916151571021831370763354907970762732882299862214830640345323866849988158205772598375257876032662830628744932304056484836531605173864494106458007298177 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (8916151571021831370763354907970762732882299862214830640345323866849988158205772598375257876032662830628744932304056484836531605173864494106458007298177 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G037082F01AtanSeries.lo) = N3.frac (8916151571021831370763354907970762732882299862214830640345323866849988158205772598375257876032662830628744932304056484836531605173864494106458007298177) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (8916151571254652355325279810329019146170564353889098929516346314375185616119925356190669271055132527949169850596989360280505327243728306405271605845887 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (8916151571254652355325279810329019146170564353889098929516346314375185616119925356190669271055132527949169850596989360280505327243728306405271605845887 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G037082F01AtanSeries.hi) = N3.frac (8916151571254652355325279810329019146170564353889098929516346314375185616119925356190669271055132527949169850596989360280505327243728306405271605845887) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G037082F01AtanShifted.lo = N3.frac (8916151571021831370763354907970762732882299862214830640345323866849988158205772598375257876032662830628744932304056484836531605173864494106458007298177) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5f0b513c4f90186f
  have hBridge17 : q11EdgeS001G037082F01AtanShifted.hi = N3.frac (8916151571254652355325279810329019146170564353889098929516346314375185616119925356190669271055132527949169850596989360280505327243728306405271605845887) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_88e6e642074c06cd
  have hInt18 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (8916151571021831370763354907970762732882299862214830640345323866849988158205772598375257876032662830628744932304056484836531605173864494106458007298177 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (8916151571021831370763354907970762732882299862214830640345323866849988158205772598375257876032662830628744932304056484836531605173864494106458007298177 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G037082F01AtanSeries.lo) = q11EdgeS001G037082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (8916151571254652355325279810329019146170564353889098929516346314375185616119925356190669271055132527949169850596989360280505327243728306405271605845887 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (8916151571254652355325279810329019146170564353889098929516346314375185616119925356190669271055132527949169850596989360280505327243728306405271605845887 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G037082F01AtanSeries.hi) = q11EdgeS001G037082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G037082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_33b57f7c577d9eba : q11EdgeS001G037082F01AtanPositive.lo = N3.frac (7499523509858790024885281096163871206876307165340554204102238277251391431588660992546884019403693317663936033051367106456912924385896439339770253327784224663669837757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G037082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d8882470c0983323 : q11EdgeS001G037082F01AtanPositive.hi = N3.frac (7499523509863230732775636621691327419142850374783129134082029591806750417746830841163839322815315675439046345999356646426212734760503130570344423724146237872881528899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G037082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F01AtanPositive_exact : atanP q11EdgeS001G037082F01AtanMagnitude = q11EdgeS001G037082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G037082F01AtanMagnitude q11EdgeS001G037082F01AtanReduced q11EdgeS001G037082F01AtanShifted q11EdgeS001G037082F01AtanPositive
    q11EdgeS001G037082F01AtanReduced_exact q11EdgeS001G037082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082F01AtanMagnitude = N3.frac (305560979321033376461) (10647044418750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10647044418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10647044418749999999 rfl
  have hInt7 : (1 : Int) * 10647044418750000000 < (305560979321033376461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 294913934902283376460 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G037082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G037082F01AtanShifted.lo = N3.frac (8916151571021831370763354907970762732882299862214830640345323866849988158205772598375257876032662830628744932304056484836531605173864494106458007298177) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5f0b513c4f90186f
  have hBridge24 : q11EdgeS001G037082F01AtanShifted.hi = N3.frac (8916151571254652355325279810329019146170564353889098929516346314375185616119925356190669271055132527949169850596989360280505327243728306405271605845887) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_88e6e642074c06cd
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (8916151571254652355325279810329019146170564353889098929516346314375185616119925356190669271055132527949169850596989360280505327243728306405271605845887 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7499523509858790024885281096163871206876307165340554204102238277251391431588660992546884019403693317663936033051367106456912924385896439339770253327784224663669837757 : Int) * 100000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G037082F01AtanShifted.hi) = N3.frac (7499523509858790024885281096163871206876307165340554204102238277251391431588660992546884019403693317663936033051367106456912924385896439339770253327784224663669837757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (8916151571021831370763354907970762732882299862214830640345323866849988158205772598375257876032662830628744932304056484836531605173864494106458007298177 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7499523509863230732775636621691327419142850374783129134082029591806750417746830841163839322815315675439046345999356646426212734760503130570344423724146237872881528899 : Int) * 200000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G037082F01AtanShifted.lo) = N3.frac (7499523509863230732775636621691327419142850374783129134082029591806750417746830841163839322815315675439046345999356646426212734760503130570344423724146237872881528899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G037082F01AtanPositive.lo = N3.frac (7499523509858790024885281096163871206876307165340554204102238277251391431588660992546884019403693317663936033051367106456912924385896439339770253327784224663669837757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_33b57f7c577d9eba
  have hBridge46 : q11EdgeS001G037082F01AtanPositive.hi = N3.frac (7499523509863230732775636621691327419142850374783129134082029591806750417746830841163839322815315675439046345999356646426212734760503130570344423724146237872881528899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d8882470c0983323
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7499523509858790024885281096163871206876307165340554204102238277251391431588660992546884019403693317663936033051367106456912924385896439339770253327784224663669837757 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7499523509858790024885281096163871206876307165340554204102238277251391431588660992546884019403693317663936033051367106456912924385896439339770253327784224663669837757 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G037082F01AtanShifted.hi) = q11EdgeS001G037082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7499523509863230732775636621691327419142850374783129134082029591806750417746830841163839322815315675439046345999356646426212734760503130570344423724146237872881528899 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7499523509863230732775636621691327419142850374783129134082029591806750417746830841163839322815315675439046345999356646426212734760503130570344423724146237872881528899 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G037082F01AtanShifted.lo) = q11EdgeS001G037082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G037082F01AtanValue_exact : atanI q11EdgeS001G037082F01AtanArgument = q11EdgeS001G037082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G037082F01AtanArgument q11EdgeS001G037082F01AtanMagnitude q11EdgeS001G037082F01AtanPositive q11EdgeS001G037082F01AtanValue
    q11EdgeS001G037082F01AtanMagnitude_exact q11EdgeS001G037082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082F01AtanArgument = N3.frac (305560979321033376461) (10647044418750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10647044418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10647044418749999999 rfl
  have hInt7 : (0 : Int) * 10647044418750000000 ≤ (305560979321033376461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 305560979321033376461 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G037082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G037082F01AtanPositive.lo = N3.frac (7499523509858790024885281096163871206876307165340554204102238277251391431588660992546884019403693317663936033051367106456912924385896439339770253327784224663669837757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_33b57f7c577d9eba
  have hBridge10 : q11EdgeS001G037082F01AtanPositive.hi = N3.frac (7499523509863230732775636621691327419142850374783129134082029591806750417746830841163839322815315675439046345999356646426212734760503130570344423724146237872881528899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d8882470c0983323
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1688812657316 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7499523509858790024885281096163871206876307165340554204102238277251391431588660992546884019403693317663936033051367106456912924385896439339770253327784224663669837757 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 73545815690854439133220941258384226665348594467593355229150574758802344815848621995107751063767294108435563760214391587272506313211830537049772845709442032894738432 rfl
  have hInt13 : (7499523509858790024885281096163871206876307165340554204102238277251391431588660992546884019403693317663936033051367106456912924385896439339770253327784224663669837757 : Int) * 1099511627776 < ((1688812657316 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4809064026287752160262058475964989948419568188044338085411499607405255640431941043224308513258975617033731245696860654535139093147675003199819705554290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS001G037082F01AtanPositive.lo) = N3.frac (1688812657316) 1099511627776 := root129_rdn_cert (1688812657316 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1688812657318 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7499523509863230732775636621691327419142850374783129134082029591806750417746830841163839322815315675439046345999356646426212734760503130570344423724146237872881528899 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 73545934714778643787242453785312650425286670885232966138100927393127213480086923924556241047614310375017072569386917416796317562355628404968546678469607343075098623 rfl
  have hInt17 : (7499523509863230732775636621691327419142850374783129134082029591806750417746830841163839322815315675439046345999356646426212734760503130570344423724146237872881528899 : Int) * 1099511627776 ≤ (1688812657318 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4809063907263827955608036963438061524659630111626698474502549254770930771767702741294860023275128600767149736887688128705615281898531205331900931721530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS001G037082F01AtanPositive.hi) = N3.frac (1688812657318) 1099511627776 := root129_rup_cert (1688812657318 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G037082F01AtanValue.lo = N3.frac (422203164329) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G037082F01AtanValue.hi = N3.frac (844406328659) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1688812657316 : Int) * 274877906944 = (422203164329 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G037082F01AtanPositive.lo) = q11EdgeS001G037082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1688812657318 : Int) * 549755813888 = (844406328659 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G037082F01AtanPositive.hi) = q11EdgeS001G037082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G037082F01 : EV := ⟨⟨((1775920881717 : Rat) / 1099511627776), ((887960440861 : Rat) / 549755813888)⟩, ⟨((1496336966801 : Rat) / 1099511627776), ((748168483401 : Rat) / 549755813888)⟩, ⟨((422203164329 : Rat) / 274877906944), ((844406328659 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G037082F01AtU_exact : edge q11EdgeS001G037082F01U q11EdgeS001G037082Y = q11EdgeS001G037082F01 := by
  refine q11Edge082_exact q11EdgeS001G037082F01U q11EdgeS001G037082Y q11EdgeS001G037082F01LogArgument q11EdgeS001G037082F01AtanArgument q11EdgeS001G037082F01LogValue q11EdgeS001G037082F01AtanValue q11EdgeS001G037082F01
    q11EdgeS001G037082F01LogArgument_exact q11EdgeS001G037082F01AtanArgument_exact q11EdgeS001G037082F01LogValue_exact q11EdgeS001G037082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082F01U = N3.frac (305560979321033376461) (78401692340371445000) := rfl
  have hBridge5 : q11EdgeS001G037082Y = N3.frac (2129408883750000) (15680338468074289) := rfl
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
  have hInt17 : 0 < (78401692340371445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78401692340371444999 rfl
  have hInt18 : (0 : Int) * 78401692340371445000 ≤ (305560979321033376461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 305560979321033376461 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G037082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15680338468074289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15680338468074288 rfl
  have hInt22 : (0 : Int) * 15680338468074289 ≤ (2129408883750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2129408883750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G037082F01LogValue.lo = N3.frac (1496336966801) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G037082F01LogValue.hi = N3.frac (748168483401) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1496336966801 : Int) * (1099511627776 : Int) = (1496336966801 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F01LogValue.lo) = N3.frac (1496336966801) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (748168483401 : Int) * (549755813888 : Int) = (748168483401 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F01LogValue.hi) = N3.frac (748168483401) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G037082F01AtanValue.lo = N3.frac (422203164329) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G037082F01AtanValue.hi = N3.frac (844406328659) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1496336966801 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (396825339025 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F01LogValue.lo) - (1 : Rat)) = N3.frac (396825339025) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3448142894622198341296770252800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (305560979321033376461 : Int) * (396825339025 : Int) * (3448142894622198341296770252800 : Int) = (4850173568475203357099071187621 : Int) * 78401692340371445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G037082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F01LogValue.lo) - (1 : Rat))) = N3.frac (4850173568475203357099071187621) (3448142894622198341296770252800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (269386163642359245413810176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2129408883750000 : Int) * (422203164329 : Int) * (269386163642359245413810176 : Int) = (56190198054345856734609375 : Int) * 15680338468074289 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G037082Y * q11EdgeS001G037082F01AtanValue.lo) = N3.frac (56190198054345856734609375) (269386163642359245413810176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3448142894622198341296770252800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (269386163642359245413810176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3448142894622198341296770252800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((4850173568475203357099071187621 : Int) * 269386163642359245413810176 + (56190198054345856734609375 : Int) * 3448142894622198341296770252800) * (3448142894622198341296770252800 : Int) = (5569408103570830323302071187621 : Int) * 3448142894622198341296770252800 * 269386163642359245413810176 := rfl
  have hBridge57 : ((q11EdgeS001G037082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082F01AtanValue.lo)) = N3.frac (5569408103570830323302071187621) (3448142894622198341296770252800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((748168483401 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (198412669513 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F01LogValue.hi) - (1 : Rat)) = N3.frac (198412669513) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (43101786182777479266209628160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (305560979321033376461 : Int) * (198412669513 : Int) * (43101786182777479266209628160000 : Int) = (60627169606092822453398906533493 : Int) * 78401692340371445000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G037082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F01LogValue.hi) - (1 : Rat))) = N3.frac (60627169606092822453398906533493) (43101786182777479266209628160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (538772327284718490827620352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2129408883750000 : Int) * (844406328659 : Int) * (538772327284718490827620352 : Int) = (112380396108824801524453125 : Int) * 15680338468074289 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G037082Y * q11EdgeS001G037082F01AtanValue.hi) = N3.frac (112380396108824801524453125) (538772327284718490827620352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (43101786182777479266209628160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (538772327284718490827620352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (43101786182777479266209628160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((60627169606092822453398906533493 : Int) * 538772327284718490827620352 + (112380396108824801524453125 : Int) * 43101786182777479266209628160000) * (43101786182777479266209628160000 : Int) = (69617601294798806575355156533493 : Int) * 43101786182777479266209628160000 * 538772327284718490827620352 := rfl
  have hBridge77 : ((q11EdgeS001G037082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082F01AtanValue.hi)) = N3.frac (69617601294798806575355156533493) (43101786182777479266209628160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3448142894622198341296770252800 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1775920881717 : Int) * 3448142894622198341296770252800 ≤ (5569408103570830323302071187621 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2345751009145514336442222903296 rfl
  have hInt80 : (5569408103570830323302071187621 : Int) * 1099511627776 < ((1775920881717 : Int)+1) * 3448142894622198341296770252800 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1102391885476684004854547349503 rfl
  have hBridge81 : (rdn ((q11EdgeS001G037082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082F01AtanValue.lo))) = N3.frac (1775920881717) 1099511627776 := root129_rdn_cert (1775920881717 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (43101786182777479266209628160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1775920881722 : Int)-1) * 43101786182777479266209628160000 < (69617601294798806575355156533493 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36605216902121241929419029741567 rfl
  have hInt84 : (69617601294798806575355156533493 : Int) * 1099511627776 ≤ (1775920881722 : Int) * 43101786182777479266209628160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6496569280656237336790598418432 rfl
  have hBridge85 : (rup ((q11EdgeS001G037082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082F01AtanValue.hi))) = N3.frac (1775920881722) 1099511627776 := root129_rup_cert (1775920881722 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G037082F01.g.lo = N3.frac (1775920881717) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1775920881717 : Int) * 1099511627776 = (1775920881717 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G037082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082F01AtanValue.lo))) = q11EdgeS001G037082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G037082F01.g.hi = N3.frac (887960440861) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1775920881722 : Int) * 549755813888 = (887960440861 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G037082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082F01AtanValue.hi))) = q11EdgeS001G037082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G037082F01.l.lo = N3.frac (1496336966801) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1496336966801 : Int) * 1099511627776 = (1496336966801 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F01LogValue.lo) = q11EdgeS001G037082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G037082F01.l.hi = N3.frac (748168483401) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (748168483401 : Int) * 549755813888 = (748168483401 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F01LogValue.hi) = q11EdgeS001G037082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G037082F01.a.lo = N3.frac (422203164329) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (422203164329 : Int) * 274877906944 = (422203164329 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G037082F01AtanValue.lo = q11EdgeS001G037082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G037082F01.a.hi = N3.frac (844406328659) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (844406328659 : Int) * 549755813888 = (844406328659 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G037082F01AtanValue.hi = q11EdgeS001G037082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G037082F01_exact : edge (q11EdgeS001G037082X + frequencyEdge 1) q11EdgeS001G037082Y = q11EdgeS001G037082F01 := by
  rw [q11EdgeS001G037082F01U_exact]
  exact q11EdgeS001G037082F01AtU_exact

end Li2Lean.P0.Q11Data
end
