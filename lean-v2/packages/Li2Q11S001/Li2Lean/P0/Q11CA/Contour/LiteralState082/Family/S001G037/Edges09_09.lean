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
def q11EdgeS001G037082F00U : Rat := ((227159286980661931461 : Rat) / 78401692340371445000)
def q11EdgeS001G037082F00LogArgument : Rat := ((51714701216417560803172780008819061594521 : Rat) / 6146825361834258508822600571388025000000)
def q11EdgeS001G037082F00AtanArgument : Rat := ((75719762326887310487 : Rat) / 3549014806250000000)
theorem q11EdgeS001G037082F00U_exact : q11EdgeS001G037082X + frequencyEdge 0 = q11EdgeS001G037082F00U := by
  have hBridge1 : q11EdgeS001G037082X = N3.frac (187958440810476208961) (78401692340371445000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187958440810476208961 : Int) * 2 + (1 : Int) * 78401692340371445000) * (78401692340371445000 : Int) = (227159286980661931461 : Int) * 78401692340371445000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G037082X + frequencyEdge 0) = N3.frac (227159286980661931461) (78401692340371445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G037082F00U = N3.frac (227159286980661931461) (78401692340371445000) := rfl
  have hInt9 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (227159286980661931461 : Int) * 78401692340371445000 = (227159286980661931461 : Int) * 78401692340371445000 := rfl
  have hBridge12 : (q11EdgeS001G037082X + frequencyEdge 0) = q11EdgeS001G037082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G037082F00LogArgument_exact : q11EdgeS001G037082F00U ^ 2 + q11EdgeS001G037082Y ^ 2 = q11EdgeS001G037082F00LogArgument := by
  have hBridge1 : q11EdgeS001G037082F00U = N3.frac (227159286980661931461) (78401692340371445000) := rfl
  have hInt2 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (227159286980661931461 : Int) * (227159286980661931461 : Int) * (6146825361834258508822600571388025000000 : Int) = (51601341661562725277821217508819061594521 : Int) * 78401692340371445000 * 78401692340371445000 := rfl
  have hBridge6 : (q11EdgeS001G037082F00U * q11EdgeS001G037082F00U) = N3.frac (51601341661562725277821217508819061594521) (6146825361834258508822600571388025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F00U ^ 2) = (q11EdgeS001G037082F00U * q11EdgeS001G037082F00U) := pow_two q11EdgeS001G037082F00U
  have hBridge8 : (q11EdgeS001G037082F00U ^ 2) = N3.frac (51601341661562725277821217508819061594521) (6146825361834258508822600571388025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((51601341661562725277821217508819061594521 : Int) * 245873014473370340352904022855521 + (4534382194193421014062500000000 : Int) * 6146825361834258508822600571388025000000) * (6146825361834258508822600571388025000000 : Int) = (51714701216417560803172780008819061594521 : Int) * 6146825361834258508822600571388025000000 * 245873014473370340352904022855521 := rfl
  have hBridge21 : ((q11EdgeS001G037082F00U ^ 2) + (q11EdgeS001G037082Y ^ 2)) = N3.frac (51714701216417560803172780008819061594521) (6146825361834258508822600571388025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G037082F00LogArgument = N3.frac (51714701216417560803172780008819061594521) (6146825361834258508822600571388025000000) := rfl
  have hInt23 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51714701216417560803172780008819061594521 : Int) * 6146825361834258508822600571388025000000 = (51714701216417560803172780008819061594521 : Int) * 6146825361834258508822600571388025000000 := rfl
  have hBridge26 : ((q11EdgeS001G037082F00U ^ 2) + (q11EdgeS001G037082Y ^ 2)) = q11EdgeS001G037082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G037082F00AtanArgument_exact : q11EdgeS001G037082F00U / q11EdgeS001G037082Y = q11EdgeS001G037082F00AtanArgument := by
  have hBridge1 : q11EdgeS001G037082F00U = N3.frac (227159286980661931461) (78401692340371445000) := rfl
  have hBridge2 : q11EdgeS001G037082Y = N3.frac (2129408883750000) (15680338468074289) := rfl
  have hInt3 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3549014806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2129408883750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (227159286980661931461 : Int) * 15680338468074289 * (3549014806250000000 : Int) = (75719762326887310487 : Int) * 78401692340371445000 * (2129408883750000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G037082F00U / q11EdgeS001G037082Y) = N3.frac (75719762326887310487) (3549014806250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G037082F00AtanArgument = N3.frac (75719762326887310487) (3549014806250000000) := rfl
  have hInt10 : (3549014806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3549014806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (75719762326887310487 : Int) * 3549014806250000000 = (75719762326887310487 : Int) * 3549014806250000000 := rfl
  have hBridge13 : (q11EdgeS001G037082F00U / q11EdgeS001G037082Y) = q11EdgeS001G037082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G037082F00LogK : Int := 3
def q11EdgeS001G037082F00LogDown : Rat := ((1156306547837 : Rat) / 1099511627776)
def q11EdgeS001G037082F00LogUp : Rat := ((578153273919 : Rat) / 549755813888)
def q11EdgeS001G037082F00LogY : Rat := ((56794920061 : Rat) / 2255818175613)
theorem q11EdgeS001G037082F00LogK_exact : logRed q11EdgeS001G037082F00LogArgument = q11EdgeS001G037082F00LogK := by
  have hBridge1 : q11EdgeS001G037082F00LogArgument = N3.frac (51714701216417560803172780008819061594521) (6146825361834258508822600571388025000000) := rfl
  have hInt2 : (6146825361834258508822600571388025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2027435511455398633519345825714966012119 : Int) * 51714701216417560803172780008819061594521 + (17057296334051561911452996763320436868350 : Int) * 6146825361834258508822600571388025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G037082F00LogArgument.num = (51714701216417560803172780008819061594521 : Int) ∧ q11EdgeS001G037082F00LogArgument.den = (6146825361834258508822600571388025000000 : Nat) := N3.canonical hInt2 (-2027435511455398633519345825714966012119) (17057296334051561911452996763320436868350) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 51714701216417560803172780008819061594521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (51714701216417560803172780008819061594521 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 51714701216417560803172780008819061594521 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6146825361834258508822600571388025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6146825361834258508822600571388025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6146825361834258508822600571388025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (49174602894674068070580804571104200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51714701216417560803172780008819061594521 : Int) * 1 * (49174602894674068070580804571104200000000 : Int) = (51714701216417560803172780008819061594521 : Int) * 6146825361834258508822600571388025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS001G037082F00LogArgument / pow2z (3 : Int)) = N3.frac (51714701216417560803172780008819061594521) (49174602894674068070580804571104200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (49174602894674068070580804571104200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49174602894674068070580804571104199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (51714701216417560803172780008819061594521 : Int) * 3 ≤ (4 : Int) * 49174602894674068070580804571104200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41554307929443589872804878257959615216437 rfl
  have hBridge42 : (q11EdgeS001G037082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (49174602894674068070580804571104200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49174602894674068070580804571104199999999 rfl
  have hInt45 : (2 : Int) * 49174602894674068070580804571104200000000 ≤ (51714701216417560803172780008819061594521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56794897859904546268356730884248784783563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G037082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 132 = 3 := rfl
  have he : (Nat.log2 q11EdgeS001G037082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G037082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 51714701216417560803172780008819061594521 : Int) - (Nat.log2 6146825361834258508822600571388025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G037082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS001G037082F00LogDown_exact : rdn (q11EdgeS001G037082F00LogArgument / pow2z q11EdgeS001G037082F00LogK) = q11EdgeS001G037082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G037082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G037082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G037082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082F00LogArgument = N3.frac (51714701216417560803172780008819061594521) (6146825361834258508822600571388025000000) := rfl
  have hInt10 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49174602894674068070580804571104200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51714701216417560803172780008819061594521 : Int) * 1 * (49174602894674068070580804571104200000000 : Int) = (51714701216417560803172780008819061594521 : Int) * 6146825361834258508822600571388025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082F00LogArgument / pow2z q11EdgeS001G037082F00LogK) = N3.frac (51714701216417560803172780008819061594521) (49174602894674068070580804571104200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49174602894674068070580804571104200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1156306547837 : Int) * 49174602894674068070580804571104200000000 ≤ (51714701216417560803172780008819061594521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16840570029519899700351144036975393015296 rfl
  have hInt18 : (51714701216417560803172780008819061594521 : Int) * 1099511627776 < ((1156306547837 : Int)+1) * 49174602894674068070580804571104200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32334032865154168370229660534128806984703 rfl
  have hBridge19 : (rdn (q11EdgeS001G037082F00LogArgument / pow2z q11EdgeS001G037082F00LogK)) = N3.frac (1156306547837) 1099511627776 := root129_rdn_cert (1156306547837 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G037082F00LogDown = N3.frac (1156306547837) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1156306547837 : Int) * 1099511627776 = (1156306547837 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G037082F00LogArgument / pow2z q11EdgeS001G037082F00LogK)) = q11EdgeS001G037082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G037082F00LogUp_exact : rup (q11EdgeS001G037082F00LogArgument / pow2z q11EdgeS001G037082F00LogK) = q11EdgeS001G037082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G037082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G037082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G037082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082F00LogArgument = N3.frac (51714701216417560803172780008819061594521) (6146825361834258508822600571388025000000) := rfl
  have hInt10 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49174602894674068070580804571104200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51714701216417560803172780008819061594521 : Int) * 1 * (49174602894674068070580804571104200000000 : Int) = (51714701216417560803172780008819061594521 : Int) * 6146825361834258508822600571388025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082F00LogArgument / pow2z q11EdgeS001G037082F00LogK) = N3.frac (51714701216417560803172780008819061594521) (49174602894674068070580804571104200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49174602894674068070580804571104200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1156306547838 : Int)-1) * 49174602894674068070580804571104200000000 < (51714701216417560803172780008819061594521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16840570029519899700351144036975393015295 rfl
  have hInt18 : (51714701216417560803172780008819061594521 : Int) * 1099511627776 ≤ (1156306547838 : Int) * 49174602894674068070580804571104200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32334032865154168370229660534128806984704 rfl
  have hBridge19 : (rup (q11EdgeS001G037082F00LogArgument / pow2z q11EdgeS001G037082F00LogK)) = N3.frac (1156306547838) 1099511627776 := root129_rup_cert (1156306547838 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G037082F00LogUp = N3.frac (578153273919) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1156306547838 : Int) * 549755813888 = (578153273919 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G037082F00LogArgument / pow2z q11EdgeS001G037082F00LogK)) = q11EdgeS001G037082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G037082F00LogY_exact : logCoordinate q11EdgeS001G037082F00LogDown = q11EdgeS001G037082F00LogY := by
  have hBridge1 : q11EdgeS001G037082F00LogDown = N3.frac (1156306547837) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1156306547837 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (56794920061 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G037082F00LogDown - (1 : Rat)) = N3.frac (56794920061) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1156306547837 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2255818175613 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G037082F00LogDown + (1 : Rat)) = N3.frac (2255818175613) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2255818175613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2255818175613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (56794920061 : Int) * 1099511627776 * (2255818175613 : Int) = (56794920061 : Int) * 1099511627776 * (2255818175613 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G037082F00LogDown - (1 : Rat)) / (q11EdgeS001G037082F00LogDown + (1 : Rat))) = N3.frac (56794920061) (2255818175613) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G037082F00LogDown = ((q11EdgeS001G037082F00LogDown - (1 : Rat)) / (q11EdgeS001G037082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G037082F00LogDown = N3.frac (56794920061) (2255818175613) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G037082F00LogY = N3.frac (56794920061) (2255818175613) := rfl
  have hInt23 : (2255818175613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2255818175613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56794920061 : Int) * 2255818175613 = (56794920061 : Int) * 2255818175613 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G037082F00LogDown = q11EdgeS001G037082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G037082F00LogH0 : Rat := ((119454014384448120133782357604245646291560123822886208469168360807158871904905091083230528635374030514082361618585551356352068 : Rat) / 119428770061563329060401538618469552832807506498220970443848919017356278520382683385488976601148203780340211572555902743794715)
def q11EdgeS001G037082F00LogH1 : Rat := ((7826088254506706046234007519164094662760861028741330276256594389600940860313741640504026412533775393 : Rat) / 23469334597776210123387055216405241286166796048154275390097558951729941210137573201359913440709631235)
def q11EdgeS001G037082F00LogH2 : Rat := ((922824847367988967361819730006089129013599067073019785151035557768214240288 : Rat) / 4612034991053187559614052442533296119105462715058357876349033549216313606315)
def q11EdgeS001G037082F00LogH3 : Rat := ((25907800319523713785950336901483105522227218221205 : Rat) / 181265188155052800730553144844830094879918899689527)
def q11EdgeS001G037082F00LogH4 : Rat := ((565706091133214335448252 : Rat) / 5088715641425963707925769)
def q11EdgeS001G037082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G037082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G037082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G037082F00LogP1 : Rat := ((3225662944735380243721 : Rat) / 5088715641425963707925769)
def q11EdgeS001G037082F00LogP2 : Rat := ((10404901433038924740381820852103157359925841 : Rat) / 25895026879293257247221877834975727839988414241361)
def q11EdgeS001G037082F00LogP3 : Rat := ((33562704996177715796375606571137419230131035656511783873065894361 : Rat) / 131772428315805358846115784072379889117298934715953082181400958549037531609)
def q11EdgeS001G037082F00LogP4 : Rat := ((108261973831255469662957436637808638311168934459189486726537231975779933506685019557281 : Rat) / 670552417079320289239630149040149751033337029947265011145644541477998320289644948610283241163132321)
def q11EdgeS001G037082F00LogP5 : Rat := ((349216637311392194190863144219967235443797504453598756467173650697687081140027605737043810960076953300082601 : Rat) / 3412250573187523687440043960527701509508785899949170584109969114781607957725219525299685045747091536581148902073025792679849)
def q11EdgeS001G037082F00LogP6 : Rat := ((1126455166660452605709798961619569995653016882790942874603501433935101648327002770382770632354036667190370999103567222372811598321 : Rat) / 17363972864244061920860935148606412367483692504465233346105624925808974155875175597066690718467778115195275904235655152781570601097973959303674128881)
theorem q11EdgeS001G037082F00LogH6_exact : hsum (q11EdgeS001G037082F00LogY ^ 2) 6 0 = q11EdgeS001G037082F00LogH6 := by
  have hBridge1 : q11EdgeS001G037082F00LogY = N3.frac (56794920061) (2255818175613) := rfl
  have hInt2 : (2255818175613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2255818175613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5088715641425963707925769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (56794920061 : Int) * (56794920061 : Int) * (5088715641425963707925769 : Int) = (3225662944735380243721 : Int) * 2255818175613 * 2255818175613 := rfl
  have hBridge6 : (q11EdgeS001G037082F00LogY * q11EdgeS001G037082F00LogY) = N3.frac (3225662944735380243721) (5088715641425963707925769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F00LogY ^ 2) = (q11EdgeS001G037082F00LogY * q11EdgeS001G037082F00LogY) := pow_two q11EdgeS001G037082F00LogY
  have hBridge8 : (q11EdgeS001G037082F00LogY ^ 2) = N3.frac (3225662944735380243721) (5088715641425963707925769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G037082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G037082F00LogH5_exact : hsum (q11EdgeS001G037082F00LogY ^ 2) 5 1 = q11EdgeS001G037082F00LogH5 := by
  have hBridge1 : q11EdgeS001G037082F00LogY = N3.frac (56794920061) (2255818175613) := rfl
  have hInt2 : (2255818175613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2255818175613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5088715641425963707925769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (56794920061 : Int) * (56794920061 : Int) * (5088715641425963707925769 : Int) = (3225662944735380243721 : Int) * 2255818175613 * 2255818175613 := rfl
  have hBridge6 : (q11EdgeS001G037082F00LogY * q11EdgeS001G037082F00LogY) = N3.frac (3225662944735380243721) (5088715641425963707925769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F00LogY ^ 2) = (q11EdgeS001G037082F00LogY * q11EdgeS001G037082F00LogY) := pow_two q11EdgeS001G037082F00LogY
  have hBridge8 : (q11EdgeS001G037082F00LogY ^ 2) = N3.frac (3225662944735380243721) (5088715641425963707925769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5088715641425963707925769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3225662944735380243721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5088715641425963707925769 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G037082F00LogY ^ 2) * q11EdgeS001G037082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G037082F00LogY ^ 2) * q11EdgeS001G037082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G037082F00LogY ^ 2) * q11EdgeS001G037082F00LogH6)) = q11EdgeS001G037082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082F00LogY ^ 2) 5 0 q11EdgeS001G037082F00LogH6 q11EdgeS001G037082F00LogH5 q11EdgeS001G037082F00LogH6_exact hBridge32
theorem q11EdgeS001G037082F00LogH4_exact : hsum (q11EdgeS001G037082F00LogY ^ 2) 4 2 = q11EdgeS001G037082F00LogH4 := by
  have hBridge1 : q11EdgeS001G037082F00LogY = N3.frac (56794920061) (2255818175613) := rfl
  have hInt2 : (2255818175613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2255818175613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5088715641425963707925769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (56794920061 : Int) * (56794920061 : Int) * (5088715641425963707925769 : Int) = (3225662944735380243721 : Int) * 2255818175613 * 2255818175613 := rfl
  have hBridge6 : (q11EdgeS001G037082F00LogY * q11EdgeS001G037082F00LogY) = N3.frac (3225662944735380243721) (5088715641425963707925769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F00LogY ^ 2) = (q11EdgeS001G037082F00LogY * q11EdgeS001G037082F00LogY) := pow_two q11EdgeS001G037082F00LogY
  have hBridge8 : (q11EdgeS001G037082F00LogY ^ 2) = N3.frac (3225662944735380243721) (5088715641425963707925769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082F00LogH4 = N3.frac (565706091133214335448252) (5088715641425963707925769) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5088715641425963707925769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5088715641425963707925769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3225662944735380243721 : Int) * (1 : Int) * (5088715641425963707925769 : Int) = (293242085885034567611 : Int) * 5088715641425963707925769 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G037082F00LogY ^ 2) * q11EdgeS001G037082F00LogH5) = N3.frac (293242085885034567611) (5088715641425963707925769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5088715641425963707925769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5088715641425963707925769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5088715641425963707925769 + (293242085885034567611 : Int) * 9) * (5088715641425963707925769 : Int) = (565706091133214335448252 : Int) * 9 * 5088715641425963707925769 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G037082F00LogY ^ 2) * q11EdgeS001G037082F00LogH5)) = N3.frac (565706091133214335448252) (5088715641425963707925769) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5088715641425963707925769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5088715641425963707925769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (565706091133214335448252 : Int) * 5088715641425963707925769 = (565706091133214335448252 : Int) * 5088715641425963707925769 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G037082F00LogY ^ 2) * q11EdgeS001G037082F00LogH5)) = q11EdgeS001G037082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082F00LogY ^ 2) 4 1 q11EdgeS001G037082F00LogH5 q11EdgeS001G037082F00LogH4 q11EdgeS001G037082F00LogH5_exact hBridge32
theorem q11EdgeS001G037082F00LogH3_exact : hsum (q11EdgeS001G037082F00LogY ^ 2) 3 3 = q11EdgeS001G037082F00LogH3 := by
  have hBridge1 : q11EdgeS001G037082F00LogY = N3.frac (56794920061) (2255818175613) := rfl
  have hInt2 : (2255818175613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2255818175613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5088715641425963707925769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (56794920061 : Int) * (56794920061 : Int) * (5088715641425963707925769 : Int) = (3225662944735380243721 : Int) * 2255818175613 * 2255818175613 := rfl
  have hBridge6 : (q11EdgeS001G037082F00LogY * q11EdgeS001G037082F00LogY) = N3.frac (3225662944735380243721) (5088715641425963707925769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F00LogY ^ 2) = (q11EdgeS001G037082F00LogY * q11EdgeS001G037082F00LogY) := pow_two q11EdgeS001G037082F00LogY
  have hBridge8 : (q11EdgeS001G037082F00LogY ^ 2) = N3.frac (3225662944735380243721) (5088715641425963707925769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082F00LogH3 = N3.frac (25907800319523713785950336901483105522227218221205) (181265188155052800730553144844830094879918899689527) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082F00LogH4 = N3.frac (565706091133214335448252) (5088715641425963707925769) := rfl
  have hInt19 : (5088715641425963707925769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5088715641425963707925769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25895026879293257247221877834975727839988414241361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3225662944735380243721 : Int) * (565706091133214335448252 : Int) * (25895026879293257247221877834975727839988414241361 : Int) = (1824777175779505532637009501053954605543425692 : Int) * 5088715641425963707925769 * 5088715641425963707925769 := rfl
  have hBridge23 : ((q11EdgeS001G037082F00LogY ^ 2) * q11EdgeS001G037082F00LogH4) = N3.frac (1824777175779505532637009501053954605543425692) (25895026879293257247221877834975727839988414241361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25895026879293257247221877834975727839988414241361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (181265188155052800730553144844830094879918899689527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 25895026879293257247221877834975727839988414241361 + (1824777175779505532637009501053954605543425692 : Int) * 7) * (181265188155052800730553144844830094879918899689527 : Int) = (25907800319523713785950336901483105522227218221205 : Int) * 7 * 25895026879293257247221877834975727839988414241361 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G037082F00LogY ^ 2) * q11EdgeS001G037082F00LogH4)) = N3.frac (25907800319523713785950336901483105522227218221205) (181265188155052800730553144844830094879918899689527) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (181265188155052800730553144844830094879918899689527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (181265188155052800730553144844830094879918899689527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25907800319523713785950336901483105522227218221205 : Int) * 181265188155052800730553144844830094879918899689527 = (25907800319523713785950336901483105522227218221205 : Int) * 181265188155052800730553144844830094879918899689527 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G037082F00LogY ^ 2) * q11EdgeS001G037082F00LogH4)) = q11EdgeS001G037082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082F00LogY ^ 2) 3 2 q11EdgeS001G037082F00LogH4 q11EdgeS001G037082F00LogH3 q11EdgeS001G037082F00LogH4_exact hBridge32
theorem q11EdgeS001G037082F00LogH2_exact : hsum (q11EdgeS001G037082F00LogY ^ 2) 2 4 = q11EdgeS001G037082F00LogH2 := by
  have hBridge1 : q11EdgeS001G037082F00LogY = N3.frac (56794920061) (2255818175613) := rfl
  have hInt2 : (2255818175613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2255818175613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5088715641425963707925769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (56794920061 : Int) * (56794920061 : Int) * (5088715641425963707925769 : Int) = (3225662944735380243721 : Int) * 2255818175613 * 2255818175613 := rfl
  have hBridge6 : (q11EdgeS001G037082F00LogY * q11EdgeS001G037082F00LogY) = N3.frac (3225662944735380243721) (5088715641425963707925769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F00LogY ^ 2) = (q11EdgeS001G037082F00LogY * q11EdgeS001G037082F00LogY) := pow_two q11EdgeS001G037082F00LogY
  have hBridge8 : (q11EdgeS001G037082F00LogY ^ 2) = N3.frac (3225662944735380243721) (5088715641425963707925769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082F00LogH2 = N3.frac (922824847367988967361819730006089129013599067073019785151035557768214240288) (4612034991053187559614052442533296119105462715058357876349033549216313606315) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082F00LogH3 = N3.frac (25907800319523713785950336901483105522227218221205) (181265188155052800730553144844830094879918899689527) := rfl
  have hInt19 : (5088715641425963707925769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (181265188155052800730553144844830094879918899689527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (922406998210637511922810488506659223821092543011671575269806709843262721263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3225662944735380243721 : Int) * (25907800319523713785950336901483105522227218221205 : Int) * (922406998210637511922810488506659223821092543011671575269806709843262721263 : Int) = (83569831470291087801848299885981038501304812269641976245769584990303805 : Int) * 5088715641425963707925769 * 181265188155052800730553144844830094879918899689527 := rfl
  have hBridge23 : ((q11EdgeS001G037082F00LogY ^ 2) * q11EdgeS001G037082F00LogH3) = N3.frac (83569831470291087801848299885981038501304812269641976245769584990303805) (922406998210637511922810488506659223821092543011671575269806709843262721263) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (922406998210637511922810488506659223821092543011671575269806709843262721263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4612034991053187559614052442533296119105462715058357876349033549216313606315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 922406998210637511922810488506659223821092543011671575269806709843262721263 + (83569831470291087801848299885981038501304812269641976245769584990303805 : Int) * 5) * (4612034991053187559614052442533296119105462715058357876349033549216313606315 : Int) = (922824847367988967361819730006089129013599067073019785151035557768214240288 : Int) * 5 * 922406998210637511922810488506659223821092543011671575269806709843262721263 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G037082F00LogY ^ 2) * q11EdgeS001G037082F00LogH3)) = N3.frac (922824847367988967361819730006089129013599067073019785151035557768214240288) (4612034991053187559614052442533296119105462715058357876349033549216313606315) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4612034991053187559614052442533296119105462715058357876349033549216313606315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4612034991053187559614052442533296119105462715058357876349033549216313606315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (922824847367988967361819730006089129013599067073019785151035557768214240288 : Int) * 4612034991053187559614052442533296119105462715058357876349033549216313606315 = (922824847367988967361819730006089129013599067073019785151035557768214240288 : Int) * 4612034991053187559614052442533296119105462715058357876349033549216313606315 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G037082F00LogY ^ 2) * q11EdgeS001G037082F00LogH3)) = q11EdgeS001G037082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082F00LogY ^ 2) 2 3 q11EdgeS001G037082F00LogH3 q11EdgeS001G037082F00LogH2 q11EdgeS001G037082F00LogH3_exact hBridge32
theorem q11EdgeS001G037082F00LogH1_exact : hsum (q11EdgeS001G037082F00LogY ^ 2) 1 5 = q11EdgeS001G037082F00LogH1 := by
  have hBridge1 : q11EdgeS001G037082F00LogY = N3.frac (56794920061) (2255818175613) := rfl
  have hInt2 : (2255818175613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2255818175613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5088715641425963707925769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (56794920061 : Int) * (56794920061 : Int) * (5088715641425963707925769 : Int) = (3225662944735380243721 : Int) * 2255818175613 * 2255818175613 := rfl
  have hBridge6 : (q11EdgeS001G037082F00LogY * q11EdgeS001G037082F00LogY) = N3.frac (3225662944735380243721) (5088715641425963707925769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F00LogY ^ 2) = (q11EdgeS001G037082F00LogY * q11EdgeS001G037082F00LogY) := pow_two q11EdgeS001G037082F00LogY
  have hBridge8 : (q11EdgeS001G037082F00LogY ^ 2) = N3.frac (3225662944735380243721) (5088715641425963707925769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082F00LogH1 = N3.frac (7826088254506706046234007519164094662760861028741330276256594389600940860313741640504026412533775393) (23469334597776210123387055216405241286166796048154275390097558951729941210137573201359913440709631235) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082F00LogH2 = N3.frac (922824847367988967361819730006089129013599067073019785151035557768214240288) (4612034991053187559614052442533296119105462715058357876349033549216313606315) := rfl
  have hInt19 : (5088715641425963707925769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4612034991053187559614052442533296119105462715058357876349033549216313606315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23469334597776210123387055216405241286166796048154275390097558951729941210137573201359913440709631235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3225662944735380243721 : Int) * (922824847367988967361819730006089129013599067073019785151035557768214240288 : Int) * (23469334597776210123387055216405241286166796048154275390097558951729941210137573201359913440709631235 : Int) = (2976721914636005104989113695680900705262346023238479557408072357627123601217240050721932297231648 : Int) * 5088715641425963707925769 * 4612034991053187559614052442533296119105462715058357876349033549216313606315 := rfl
  have hBridge23 : ((q11EdgeS001G037082F00LogY ^ 2) * q11EdgeS001G037082F00LogH2) = N3.frac (2976721914636005104989113695680900705262346023238479557408072357627123601217240050721932297231648) (23469334597776210123387055216405241286166796048154275390097558951729941210137573201359913440709631235) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23469334597776210123387055216405241286166796048154275390097558951729941210137573201359913440709631235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23469334597776210123387055216405241286166796048154275390097558951729941210137573201359913440709631235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 23469334597776210123387055216405241286166796048154275390097558951729941210137573201359913440709631235 + (2976721914636005104989113695680900705262346023238479557408072357627123601217240050721932297231648 : Int) * 3) * (23469334597776210123387055216405241286166796048154275390097558951729941210137573201359913440709631235 : Int) = (7826088254506706046234007519164094662760861028741330276256594389600940860313741640504026412533775393 : Int) * 3 * 23469334597776210123387055216405241286166796048154275390097558951729941210137573201359913440709631235 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G037082F00LogY ^ 2) * q11EdgeS001G037082F00LogH2)) = N3.frac (7826088254506706046234007519164094662760861028741330276256594389600940860313741640504026412533775393) (23469334597776210123387055216405241286166796048154275390097558951729941210137573201359913440709631235) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23469334597776210123387055216405241286166796048154275390097558951729941210137573201359913440709631235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23469334597776210123387055216405241286166796048154275390097558951729941210137573201359913440709631235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7826088254506706046234007519164094662760861028741330276256594389600940860313741640504026412533775393 : Int) * 23469334597776210123387055216405241286166796048154275390097558951729941210137573201359913440709631235 = (7826088254506706046234007519164094662760861028741330276256594389600940860313741640504026412533775393 : Int) * 23469334597776210123387055216405241286166796048154275390097558951729941210137573201359913440709631235 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G037082F00LogY ^ 2) * q11EdgeS001G037082F00LogH2)) = q11EdgeS001G037082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082F00LogY ^ 2) 1 4 q11EdgeS001G037082F00LogH2 q11EdgeS001G037082F00LogH1 q11EdgeS001G037082F00LogH2_exact hBridge32
theorem q11EdgeS001G037082F00LogH0_exact : hsum (q11EdgeS001G037082F00LogY ^ 2) 0 6 = q11EdgeS001G037082F00LogH0 := by
  have hBridge1 : q11EdgeS001G037082F00LogY = N3.frac (56794920061) (2255818175613) := rfl
  have hInt2 : (2255818175613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2255818175613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5088715641425963707925769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (56794920061 : Int) * (56794920061 : Int) * (5088715641425963707925769 : Int) = (3225662944735380243721 : Int) * 2255818175613 * 2255818175613 := rfl
  have hBridge6 : (q11EdgeS001G037082F00LogY * q11EdgeS001G037082F00LogY) = N3.frac (3225662944735380243721) (5088715641425963707925769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F00LogY ^ 2) = (q11EdgeS001G037082F00LogY * q11EdgeS001G037082F00LogY) := pow_two q11EdgeS001G037082F00LogY
  have hBridge8 : (q11EdgeS001G037082F00LogY ^ 2) = N3.frac (3225662944735380243721) (5088715641425963707925769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082F00LogH0 = N3.frac (119454014384448120133782357604245646291560123822886208469168360807158871904905091083230528635374030514082361618585551356352068) (119428770061563329060401538618469552832807506498220970443848919017356278520382683385488976601148203780340211572555902743794715) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082F00LogH1 = N3.frac (7826088254506706046234007519164094662760861028741330276256594389600940860313741640504026412533775393) (23469334597776210123387055216405241286166796048154275390097558951729941210137573201359913440709631235) := rfl
  have hInt19 : (5088715641425963707925769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23469334597776210123387055216405241286166796048154275390097558951729941210137573201359913440709631235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (119428770061563329060401538618469552832807506498220970443848919017356278520382683385488976601148203780340211572555902743794715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3225662944735380243721 : Int) * (7826088254506706046234007519164094662760861028741330276256594389600940860313741640504026412533775393 : Int) * (119428770061563329060401538618469552832807506498220970443848919017356278520382683385488976601148203780340211572555902743794715 : Int) = (25244322884791073380818985776093458752617324665238025319441789802593384522407697741552034225826733742150046029648612557353 : Int) * 5088715641425963707925769 * 23469334597776210123387055216405241286166796048154275390097558951729941210137573201359913440709631235 := rfl
  have hBridge23 : ((q11EdgeS001G037082F00LogY ^ 2) * q11EdgeS001G037082F00LogH1) = N3.frac (25244322884791073380818985776093458752617324665238025319441789802593384522407697741552034225826733742150046029648612557353) (119428770061563329060401538618469552832807506498220970443848919017356278520382683385488976601148203780340211572555902743794715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (119428770061563329060401538618469552832807506498220970443848919017356278520382683385488976601148203780340211572555902743794715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (119428770061563329060401538618469552832807506498220970443848919017356278520382683385488976601148203780340211572555902743794715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 119428770061563329060401538618469552832807506498220970443848919017356278520382683385488976601148203780340211572555902743794715 + (25244322884791073380818985776093458752617324665238025319441789802593384522407697741552034225826733742150046029648612557353 : Int) * 1) * (119428770061563329060401538618469552832807506498220970443848919017356278520382683385488976601148203780340211572555902743794715 : Int) = (119454014384448120133782357604245646291560123822886208469168360807158871904905091083230528635374030514082361618585551356352068 : Int) * 1 * 119428770061563329060401538618469552832807506498220970443848919017356278520382683385488976601148203780340211572555902743794715 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G037082F00LogY ^ 2) * q11EdgeS001G037082F00LogH1)) = N3.frac (119454014384448120133782357604245646291560123822886208469168360807158871904905091083230528635374030514082361618585551356352068) (119428770061563329060401538618469552832807506498220970443848919017356278520382683385488976601148203780340211572555902743794715) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (119428770061563329060401538618469552832807506498220970443848919017356278520382683385488976601148203780340211572555902743794715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (119428770061563329060401538618469552832807506498220970443848919017356278520382683385488976601148203780340211572555902743794715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (119454014384448120133782357604245646291560123822886208469168360807158871904905091083230528635374030514082361618585551356352068 : Int) * 119428770061563329060401538618469552832807506498220970443848919017356278520382683385488976601148203780340211572555902743794715 = (119454014384448120133782357604245646291560123822886208469168360807158871904905091083230528635374030514082361618585551356352068 : Int) * 119428770061563329060401538618469552832807506498220970443848919017356278520382683385488976601148203780340211572555902743794715 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G037082F00LogY ^ 2) * q11EdgeS001G037082F00LogH1)) = q11EdgeS001G037082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082F00LogY ^ 2) 0 5 q11EdgeS001G037082F00LogH1 q11EdgeS001G037082F00LogH0 q11EdgeS001G037082F00LogH1_exact hBridge32
theorem q11EdgeS001G037082F00LogP0_exact : (q11EdgeS001G037082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G037082F00LogP0 := by
  have hBridge1 : q11EdgeS001G037082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G037082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G037082F00LogP1_exact : (q11EdgeS001G037082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G037082F00LogP1 := by
  have hBridge1 : q11EdgeS001G037082F00LogP1 = N3.frac (3225662944735380243721) (5088715641425963707925769) := rfl
  have hBridge2 : q11EdgeS001G037082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G037082F00LogY = N3.frac (56794920061) (2255818175613) := rfl
  have hInt4 : (2255818175613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2255818175613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5088715641425963707925769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (56794920061 : Int) * (56794920061 : Int) * (5088715641425963707925769 : Int) = (3225662944735380243721 : Int) * 2255818175613 * 2255818175613 := rfl
  have hBridge8 : (q11EdgeS001G037082F00LogY * q11EdgeS001G037082F00LogY) = N3.frac (3225662944735380243721) (5088715641425963707925769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082F00LogY ^ 2) = (q11EdgeS001G037082F00LogY * q11EdgeS001G037082F00LogY) := pow_two q11EdgeS001G037082F00LogY
  have hBridge10 : (q11EdgeS001G037082F00LogY ^ 2) = N3.frac (3225662944735380243721) (5088715641425963707925769) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5088715641425963707925769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5088715641425963707925769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3225662944735380243721 : Int) * (5088715641425963707925769 : Int) = (3225662944735380243721 : Int) * 1 * 5088715641425963707925769 := rfl
  have hBridge15 : (q11EdgeS001G037082F00LogP0 * (q11EdgeS001G037082F00LogY ^ 2)) = N3.frac (3225662944735380243721) (5088715641425963707925769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5088715641425963707925769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5088715641425963707925769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3225662944735380243721 : Int) * 5088715641425963707925769 = (3225662944735380243721 : Int) * 5088715641425963707925769 := rfl
  have hBridge19 : (q11EdgeS001G037082F00LogP0 * (q11EdgeS001G037082F00LogY ^ 2)) = q11EdgeS001G037082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082F00LogY ^ 2) 0 q11EdgeS001G037082F00LogP0 q11EdgeS001G037082F00LogP1 q11EdgeS001G037082F00LogP0_exact hBridge19
theorem q11EdgeS001G037082F00LogP2_exact : (q11EdgeS001G037082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G037082F00LogP2 := by
  have hBridge1 : q11EdgeS001G037082F00LogP2 = N3.frac (10404901433038924740381820852103157359925841) (25895026879293257247221877834975727839988414241361) := rfl
  have hBridge2 : q11EdgeS001G037082F00LogP1 = N3.frac (3225662944735380243721) (5088715641425963707925769) := rfl
  have hBridge3 : q11EdgeS001G037082F00LogY = N3.frac (56794920061) (2255818175613) := rfl
  have hInt4 : (2255818175613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2255818175613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5088715641425963707925769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (56794920061 : Int) * (56794920061 : Int) * (5088715641425963707925769 : Int) = (3225662944735380243721 : Int) * 2255818175613 * 2255818175613 := rfl
  have hBridge8 : (q11EdgeS001G037082F00LogY * q11EdgeS001G037082F00LogY) = N3.frac (3225662944735380243721) (5088715641425963707925769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082F00LogY ^ 2) = (q11EdgeS001G037082F00LogY * q11EdgeS001G037082F00LogY) := pow_two q11EdgeS001G037082F00LogY
  have hBridge10 : (q11EdgeS001G037082F00LogY ^ 2) = N3.frac (3225662944735380243721) (5088715641425963707925769) := hBridge9.trans hBridge8
  have hInt11 : (5088715641425963707925769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5088715641425963707925769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25895026879293257247221877834975727839988414241361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3225662944735380243721 : Int) * (3225662944735380243721 : Int) * (25895026879293257247221877834975727839988414241361 : Int) = (10404901433038924740381820852103157359925841 : Int) * 5088715641425963707925769 * 5088715641425963707925769 := rfl
  have hBridge15 : (q11EdgeS001G037082F00LogP1 * (q11EdgeS001G037082F00LogY ^ 2)) = N3.frac (10404901433038924740381820852103157359925841) (25895026879293257247221877834975727839988414241361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25895026879293257247221877834975727839988414241361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25895026879293257247221877834975727839988414241361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10404901433038924740381820852103157359925841 : Int) * 25895026879293257247221877834975727839988414241361 = (10404901433038924740381820852103157359925841 : Int) * 25895026879293257247221877834975727839988414241361 := rfl
  have hBridge19 : (q11EdgeS001G037082F00LogP1 * (q11EdgeS001G037082F00LogY ^ 2)) = q11EdgeS001G037082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082F00LogY ^ 2) 1 q11EdgeS001G037082F00LogP1 q11EdgeS001G037082F00LogP2 q11EdgeS001G037082F00LogP1_exact hBridge19
theorem q11EdgeS001G037082F00LogP3_exact : (q11EdgeS001G037082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G037082F00LogP3 := by
  have hBridge1 : q11EdgeS001G037082F00LogP3 = N3.frac (33562704996177715796375606571137419230131035656511783873065894361) (131772428315805358846115784072379889117298934715953082181400958549037531609) := rfl
  have hBridge2 : q11EdgeS001G037082F00LogP2 = N3.frac (10404901433038924740381820852103157359925841) (25895026879293257247221877834975727839988414241361) := rfl
  have hBridge3 : q11EdgeS001G037082F00LogY = N3.frac (56794920061) (2255818175613) := rfl
  have hInt4 : (2255818175613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2255818175613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5088715641425963707925769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (56794920061 : Int) * (56794920061 : Int) * (5088715641425963707925769 : Int) = (3225662944735380243721 : Int) * 2255818175613 * 2255818175613 := rfl
  have hBridge8 : (q11EdgeS001G037082F00LogY * q11EdgeS001G037082F00LogY) = N3.frac (3225662944735380243721) (5088715641425963707925769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082F00LogY ^ 2) = (q11EdgeS001G037082F00LogY * q11EdgeS001G037082F00LogY) := pow_two q11EdgeS001G037082F00LogY
  have hBridge10 : (q11EdgeS001G037082F00LogY ^ 2) = N3.frac (3225662944735380243721) (5088715641425963707925769) := hBridge9.trans hBridge8
  have hInt11 : (25895026879293257247221877834975727839988414241361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5088715641425963707925769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (131772428315805358846115784072379889117298934715953082181400958549037531609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10404901433038924740381820852103157359925841 : Int) * (3225662944735380243721 : Int) * (131772428315805358846115784072379889117298934715953082181400958549037531609 : Int) = (33562704996177715796375606571137419230131035656511783873065894361 : Int) * 25895026879293257247221877834975727839988414241361 * 5088715641425963707925769 := rfl
  have hBridge15 : (q11EdgeS001G037082F00LogP2 * (q11EdgeS001G037082F00LogY ^ 2)) = N3.frac (33562704996177715796375606571137419230131035656511783873065894361) (131772428315805358846115784072379889117298934715953082181400958549037531609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (131772428315805358846115784072379889117298934715953082181400958549037531609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (131772428315805358846115784072379889117298934715953082181400958549037531609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33562704996177715796375606571137419230131035656511783873065894361 : Int) * 131772428315805358846115784072379889117298934715953082181400958549037531609 = (33562704996177715796375606571137419230131035656511783873065894361 : Int) * 131772428315805358846115784072379889117298934715953082181400958549037531609 := rfl
  have hBridge19 : (q11EdgeS001G037082F00LogP2 * (q11EdgeS001G037082F00LogY ^ 2)) = q11EdgeS001G037082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082F00LogY ^ 2) 2 q11EdgeS001G037082F00LogP2 q11EdgeS001G037082F00LogP3 q11EdgeS001G037082F00LogP2_exact hBridge19
theorem q11EdgeS001G037082F00LogP4_exact : (q11EdgeS001G037082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G037082F00LogP4 := by
  have hBridge1 : q11EdgeS001G037082F00LogP4 = N3.frac (108261973831255469662957436637808638311168934459189486726537231975779933506685019557281) (670552417079320289239630149040149751033337029947265011145644541477998320289644948610283241163132321) := rfl
  have hBridge2 : q11EdgeS001G037082F00LogP3 = N3.frac (33562704996177715796375606571137419230131035656511783873065894361) (131772428315805358846115784072379889117298934715953082181400958549037531609) := rfl
  have hBridge3 : q11EdgeS001G037082F00LogY = N3.frac (56794920061) (2255818175613) := rfl
  have hInt4 : (2255818175613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2255818175613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5088715641425963707925769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (56794920061 : Int) * (56794920061 : Int) * (5088715641425963707925769 : Int) = (3225662944735380243721 : Int) * 2255818175613 * 2255818175613 := rfl
  have hBridge8 : (q11EdgeS001G037082F00LogY * q11EdgeS001G037082F00LogY) = N3.frac (3225662944735380243721) (5088715641425963707925769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082F00LogY ^ 2) = (q11EdgeS001G037082F00LogY * q11EdgeS001G037082F00LogY) := pow_two q11EdgeS001G037082F00LogY
  have hBridge10 : (q11EdgeS001G037082F00LogY ^ 2) = N3.frac (3225662944735380243721) (5088715641425963707925769) := hBridge9.trans hBridge8
  have hInt11 : (131772428315805358846115784072379889117298934715953082181400958549037531609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5088715641425963707925769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (670552417079320289239630149040149751033337029947265011145644541477998320289644948610283241163132321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33562704996177715796375606571137419230131035656511783873065894361 : Int) * (3225662944735380243721 : Int) * (670552417079320289239630149040149751033337029947265011145644541477998320289644948610283241163132321 : Int) = (108261973831255469662957436637808638311168934459189486726537231975779933506685019557281 : Int) * 131772428315805358846115784072379889117298934715953082181400958549037531609 * 5088715641425963707925769 := rfl
  have hBridge15 : (q11EdgeS001G037082F00LogP3 * (q11EdgeS001G037082F00LogY ^ 2)) = N3.frac (108261973831255469662957436637808638311168934459189486726537231975779933506685019557281) (670552417079320289239630149040149751033337029947265011145644541477998320289644948610283241163132321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (670552417079320289239630149040149751033337029947265011145644541477998320289644948610283241163132321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (670552417079320289239630149040149751033337029947265011145644541477998320289644948610283241163132321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (108261973831255469662957436637808638311168934459189486726537231975779933506685019557281 : Int) * 670552417079320289239630149040149751033337029947265011145644541477998320289644948610283241163132321 = (108261973831255469662957436637808638311168934459189486726537231975779933506685019557281 : Int) * 670552417079320289239630149040149751033337029947265011145644541477998320289644948610283241163132321 := rfl
  have hBridge19 : (q11EdgeS001G037082F00LogP3 * (q11EdgeS001G037082F00LogY ^ 2)) = q11EdgeS001G037082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082F00LogY ^ 2) 3 q11EdgeS001G037082F00LogP3 q11EdgeS001G037082F00LogP4 q11EdgeS001G037082F00LogP3_exact hBridge19
theorem q11EdgeS001G037082F00LogP5_exact : (q11EdgeS001G037082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G037082F00LogP5 := by
  have hBridge1 : q11EdgeS001G037082F00LogP5 = N3.frac (349216637311392194190863144219967235443797504453598756467173650697687081140027605737043810960076953300082601) (3412250573187523687440043960527701509508785899949170584109969114781607957725219525299685045747091536581148902073025792679849) := rfl
  have hBridge2 : q11EdgeS001G037082F00LogP4 = N3.frac (108261973831255469662957436637808638311168934459189486726537231975779933506685019557281) (670552417079320289239630149040149751033337029947265011145644541477998320289644948610283241163132321) := rfl
  have hBridge3 : q11EdgeS001G037082F00LogY = N3.frac (56794920061) (2255818175613) := rfl
  have hInt4 : (2255818175613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2255818175613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5088715641425963707925769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (56794920061 : Int) * (56794920061 : Int) * (5088715641425963707925769 : Int) = (3225662944735380243721 : Int) * 2255818175613 * 2255818175613 := rfl
  have hBridge8 : (q11EdgeS001G037082F00LogY * q11EdgeS001G037082F00LogY) = N3.frac (3225662944735380243721) (5088715641425963707925769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082F00LogY ^ 2) = (q11EdgeS001G037082F00LogY * q11EdgeS001G037082F00LogY) := pow_two q11EdgeS001G037082F00LogY
  have hBridge10 : (q11EdgeS001G037082F00LogY ^ 2) = N3.frac (3225662944735380243721) (5088715641425963707925769) := hBridge9.trans hBridge8
  have hInt11 : (670552417079320289239630149040149751033337029947265011145644541477998320289644948610283241163132321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5088715641425963707925769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3412250573187523687440043960527701509508785899949170584109969114781607957725219525299685045747091536581148902073025792679849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (108261973831255469662957436637808638311168934459189486726537231975779933506685019557281 : Int) * (3225662944735380243721 : Int) * (3412250573187523687440043960527701509508785899949170584109969114781607957725219525299685045747091536581148902073025792679849 : Int) = (349216637311392194190863144219967235443797504453598756467173650697687081140027605737043810960076953300082601 : Int) * 670552417079320289239630149040149751033337029947265011145644541477998320289644948610283241163132321 * 5088715641425963707925769 := rfl
  have hBridge15 : (q11EdgeS001G037082F00LogP4 * (q11EdgeS001G037082F00LogY ^ 2)) = N3.frac (349216637311392194190863144219967235443797504453598756467173650697687081140027605737043810960076953300082601) (3412250573187523687440043960527701509508785899949170584109969114781607957725219525299685045747091536581148902073025792679849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3412250573187523687440043960527701509508785899949170584109969114781607957725219525299685045747091536581148902073025792679849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3412250573187523687440043960527701509508785899949170584109969114781607957725219525299685045747091536581148902073025792679849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (349216637311392194190863144219967235443797504453598756467173650697687081140027605737043810960076953300082601 : Int) * 3412250573187523687440043960527701509508785899949170584109969114781607957725219525299685045747091536581148902073025792679849 = (349216637311392194190863144219967235443797504453598756467173650697687081140027605737043810960076953300082601 : Int) * 3412250573187523687440043960527701509508785899949170584109969114781607957725219525299685045747091536581148902073025792679849 := rfl
  have hBridge19 : (q11EdgeS001G037082F00LogP4 * (q11EdgeS001G037082F00LogY ^ 2)) = q11EdgeS001G037082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082F00LogY ^ 2) 4 q11EdgeS001G037082F00LogP4 q11EdgeS001G037082F00LogP5 q11EdgeS001G037082F00LogP4_exact hBridge19
theorem q11EdgeS001G037082F00LogP6_exact : (q11EdgeS001G037082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G037082F00LogP6 := by
  have hBridge1 : q11EdgeS001G037082F00LogP6 = N3.frac (1126455166660452605709798961619569995653016882790942874603501433935101648327002770382770632354036667190370999103567222372811598321) (17363972864244061920860935148606412367483692504465233346105624925808974155875175597066690718467778115195275904235655152781570601097973959303674128881) := rfl
  have hBridge2 : q11EdgeS001G037082F00LogP5 = N3.frac (349216637311392194190863144219967235443797504453598756467173650697687081140027605737043810960076953300082601) (3412250573187523687440043960527701509508785899949170584109969114781607957725219525299685045747091536581148902073025792679849) := rfl
  have hBridge3 : q11EdgeS001G037082F00LogY = N3.frac (56794920061) (2255818175613) := rfl
  have hInt4 : (2255818175613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2255818175613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5088715641425963707925769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (56794920061 : Int) * (56794920061 : Int) * (5088715641425963707925769 : Int) = (3225662944735380243721 : Int) * 2255818175613 * 2255818175613 := rfl
  have hBridge8 : (q11EdgeS001G037082F00LogY * q11EdgeS001G037082F00LogY) = N3.frac (3225662944735380243721) (5088715641425963707925769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082F00LogY ^ 2) = (q11EdgeS001G037082F00LogY * q11EdgeS001G037082F00LogY) := pow_two q11EdgeS001G037082F00LogY
  have hBridge10 : (q11EdgeS001G037082F00LogY ^ 2) = N3.frac (3225662944735380243721) (5088715641425963707925769) := hBridge9.trans hBridge8
  have hInt11 : (3412250573187523687440043960527701509508785899949170584109969114781607957725219525299685045747091536581148902073025792679849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5088715641425963707925769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17363972864244061920860935148606412367483692504465233346105624925808974155875175597066690718467778115195275904235655152781570601097973959303674128881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (349216637311392194190863144219967235443797504453598756467173650697687081140027605737043810960076953300082601 : Int) * (3225662944735380243721 : Int) * (17363972864244061920860935148606412367483692504465233346105624925808974155875175597066690718467778115195275904235655152781570601097973959303674128881 : Int) = (1126455166660452605709798961619569995653016882790942874603501433935101648327002770382770632354036667190370999103567222372811598321 : Int) * 3412250573187523687440043960527701509508785899949170584109969114781607957725219525299685045747091536581148902073025792679849 * 5088715641425963707925769 := rfl
  have hBridge15 : (q11EdgeS001G037082F00LogP5 * (q11EdgeS001G037082F00LogY ^ 2)) = N3.frac (1126455166660452605709798961619569995653016882790942874603501433935101648327002770382770632354036667190370999103567222372811598321) (17363972864244061920860935148606412367483692504465233346105624925808974155875175597066690718467778115195275904235655152781570601097973959303674128881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17363972864244061920860935148606412367483692504465233346105624925808974155875175597066690718467778115195275904235655152781570601097973959303674128881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17363972864244061920860935148606412367483692504465233346105624925808974155875175597066690718467778115195275904235655152781570601097973959303674128881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1126455166660452605709798961619569995653016882790942874603501433935101648327002770382770632354036667190370999103567222372811598321 : Int) * 17363972864244061920860935148606412367483692504465233346105624925808974155875175597066690718467778115195275904235655152781570601097973959303674128881 = (1126455166660452605709798961619569995653016882790942874603501433935101648327002770382770632354036667190370999103567222372811598321 : Int) * 17363972864244061920860935148606412367483692504465233346105624925808974155875175597066690718467778115195275904235655152781570601097973959303674128881 := rfl
  have hBridge19 : (q11EdgeS001G037082F00LogP5 * (q11EdgeS001G037082F00LogY ^ 2)) = q11EdgeS001G037082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082F00LogY ^ 2) 5 q11EdgeS001G037082F00LogP5 q11EdgeS001G037082F00LogP6 q11EdgeS001G037082F00LogP5_exact hBridge19
def q11EdgeS001G037082F00LogPositive : QI := ⟨((1170873423421 : Rat) / 549755813888), ((585436711711 : Rat) / 274877906944)⟩
theorem q11EdgeS001G037082F00LogPositive_exact : logPos q11EdgeS001G037082F00LogArgument q11EdgeS001G037082F00LogK = q11EdgeS001G037082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G037082F00LogArgument q11EdgeS001G037082F00LogK q11EdgeS001G037082F00LogDown q11EdgeS001G037082F00LogUp q11EdgeS001G037082F00LogY q11EdgeS001G037082F00LogH0 q11EdgeS001G037082F00LogP6 q11EdgeS001G037082F00LogPositive
    q11EdgeS001G037082F00LogDown_exact q11EdgeS001G037082F00LogUp_exact q11EdgeS001G037082F00LogY_exact q11EdgeS001G037082F00LogH0_exact q11EdgeS001G037082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082F00LogDown = N3.frac (1156306547837) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G037082F00LogUp = N3.frac (578153273919) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G037082F00LogY = N3.frac (56794920061) (2255818175613) := rfl
  have hBridge7 : q11EdgeS001G037082F00LogH0 = N3.frac (119454014384448120133782357604245646291560123822886208469168360807158871904905091083230528635374030514082361618585551356352068) (119428770061563329060401538618469552832807506498220970443848919017356278520382683385488976601148203780340211572555902743794715) := rfl
  have hBridge8 : q11EdgeS001G037082F00LogP6 = N3.frac (1126455166660452605709798961619569995653016882790942874603501433935101648327002770382770632354036667190370999103567222372811598321) (17363972864244061920860935148606412367483692504465233346105624925808974155875175597066690718467778115195275904235655152781570601097973959303674128881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1156306547837 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1156306547836 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G037082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2255818175613 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2255818175612 rfl
  have hInt15 : (0 : Int) * 2255818175613 ≤ (56794920061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56794920061 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G037082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2255818175613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (119428770061563329060401538618469552832807506498220970443848919017356278520382683385488976601148203780340211572555902743794715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (269409590195980262655697784327534151137491745321628471776781663355534820894280763869251149594324586612799005866065486306961254947891285295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (56794920061 : Int) * (119454014384448120133782357604245646291560123822886208469168360807158871904905091083230528635374030514082361618585551356352068 : Int) * (269409590195980262655697784327534151137491745321628471776781663355534820894280763869251149594324586612799005866065486306961254947891285295 : Int) = (6784381197930275104599893625705246955336438331496083932305798235192993566366023441864001771480839479882682462897660961173625826632036148 : Int) * 2255818175613 * 119428770061563329060401538618469552832807506498220970443848919017356278520382683385488976601148203780340211572555902743794715 := rfl
  have hBridge21 : (q11EdgeS001G037082F00LogY * q11EdgeS001G037082F00LogH0) = N3.frac (6784381197930275104599893625705246955336438331496083932305798235192993566366023441864001771480839479882682462897660961173625826632036148) (269409590195980262655697784327534151137491745321628471776781663355534820894280763869251149594324586612799005866065486306961254947891285295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (269409590195980262655697784327534151137491745321628471776781663355534820894280763869251149594324586612799005866065486306961254947891285295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (269409590195980262655697784327534151137491745321628471776781663355534820894280763869251149594324586612799005866065486306961254947891285295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (6784381197930275104599893625705246955336438331496083932305798235192993566366023441864001771480839479882682462897660961173625826632036148 : Int) * (269409590195980262655697784327534151137491745321628471776781663355534820894280763869251149594324586612799005866065486306961254947891285295 : Int) = (13568762395860550209199787251410493910672876662992167864611596470385987132732046883728003542961678959765364925795321922347251653264072296 : Int) * 1 * 269409590195980262655697784327534151137491745321628471776781663355534820894280763869251149594324586612799005866065486306961254947891285295 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G037082F00LogY * q11EdgeS001G037082F00LogH0)) = N3.frac (13568762395860550209199787251410493910672876662992167864611596470385987132732046883728003542961678959765364925795321922347251653264072296) (269409590195980262655697784327534151137491745321628471776781663355534820894280763869251149594324586612799005866065486306961254947891285295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2255818175613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17363972864244061920860935148606412367483692504465233346105624925808974155875175597066690718467778115195275904235655152781570601097973959303674128881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (39169965588012677882685119113210424186210223348951445542998322218535658558449405300731000250825303434545495043529054505973525375657587391546996481260204453179053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56794920061 : Int) * (1126455166660452605709798961619569995653016882790942874603501433935101648327002770382770632354036667190370999103567222372811598321 : Int) * (39169965588012677882685119113210424186210223348951445542998322218535658558449405300731000250825303434545495043529054505973525375657587391546996481260204453179053 : Int) = (63976931142780838071367184189564284996307211351595007137923411011042970778641456731614996436245932763739982363019803054603645466454836817581 : Int) * 2255818175613 * 17363972864244061920860935148606412367483692504465233346105624925808974155875175597066690718467778115195275904235655152781570601097973959303674128881 := rfl
  have hBridge31 : (q11EdgeS001G037082F00LogY * q11EdgeS001G037082F00LogP6) = N3.frac (63976931142780838071367184189564284996307211351595007137923411011042970778641456731614996436245932763739982363019803054603645466454836817581) (39169965588012677882685119113210424186210223348951445542998322218535658558449405300731000250825303434545495043529054505973525375657587391546996481260204453179053) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2255818175613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2255818175613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5088715641425963707925769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (56794920061 : Int) * (56794920061 : Int) * (5088715641425963707925769 : Int) = (3225662944735380243721 : Int) * 2255818175613 * 2255818175613 := rfl
  have hBridge36 : (q11EdgeS001G037082F00LogY * q11EdgeS001G037082F00LogY) = N3.frac (3225662944735380243721) (5088715641425963707925769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G037082F00LogY ^ 2) = (q11EdgeS001G037082F00LogY * q11EdgeS001G037082F00LogY) := pow_two q11EdgeS001G037082F00LogY
  have hBridge38 : (q11EdgeS001G037082F00LogY ^ 2) = N3.frac (3225662944735380243721) (5088715641425963707925769) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5088715641425963707925769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5088715641425963707925769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5088715641425963707925769 - (3225662944735380243721 : Int) * 1) * (5088715641425963707925769 : Int) = (5085489978481228327682048 : Int) * 1 * 5088715641425963707925769 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G037082F00LogY ^ 2)) = N3.frac (5085489978481228327682048) (5088715641425963707925769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (39169965588012677882685119113210424186210223348951445542998322218535658558449405300731000250825303434545495043529054505973525375657587391546996481260204453179053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5088715641425963707925769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (39145136315668348804939320082608296086165457510947322632935437668302159877347469432936468943237160994170881955696942826743540287790932845095593683574054480510976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5085489978481228327682048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (63976931142780838071367184189564284996307211351595007137923411011042970778641456731614996436245932763739982363019803054603645466454836817581 : Int) * 5088715641425963707925769 * (39145136315668348804939320082608296086165457510947322632935437668302159877347469432936468943237160994170881955696942826743540287790932845095593683574054480510976 : Int) = (63976931142780838071367184189564284996307211351595007137923411011042970778641456731614996436245932763739982363019803054603645466454836817581 : Int) * 39169965588012677882685119113210424186210223348951445542998322218535658558449405300731000250825303434545495043529054505973525375657587391546996481260204453179053 * (5085489978481228327682048 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G037082F00LogY * q11EdgeS001G037082F00LogP6) / ((1 : Rat) - (q11EdgeS001G037082F00LogY ^ 2))) = N3.frac (63976931142780838071367184189564284996307211351595007137923411011042970778641456731614996436245932763739982363019803054603645466454836817581) (39145136315668348804939320082608296086165457510947322632935437668302159877347469432936468943237160994170881955696942826743540287790932845095593683574054480510976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (39145136315668348804939320082608296086165457510947322632935437668302159877347469432936468943237160994170881955696942826743540287790932845095593683574054480510976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19572568157834174402469660041304148043082728755473661316467718834151079938673734716468234471618580497085440977848471413371770143895466422547796841787027240255488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (63976931142780838071367184189564284996307211351595007137923411011042970778641456731614996436245932763739982363019803054603645466454836817581 : Int) * (19572568157834174402469660041304148043082728755473661316467718834151079938673734716468234471618580497085440977848471413371770143895466422547796841787027240255488 : Int) = (63976931142780838071367184189564284996307211351595007137923411011042970778641456731614996436245932763739982363019803054603645466454836817581 : Int) * 1 * 39145136315668348804939320082608296086165457510947322632935437668302159877347469432936468943237160994170881955696942826743540287790932845095593683574054480510976 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G037082F00LogY * q11EdgeS001G037082F00LogP6) / ((1 : Rat) - (q11EdgeS001G037082F00LogY ^ 2)))) = N3.frac (63976931142780838071367184189564284996307211351595007137923411011042970778641456731614996436245932763739982363019803054603645466454836817581) (19572568157834174402469660041304148043082728755473661316467718834151079938673734716468234471618580497085440977848471413371770143895466422547796841787027240255488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS001G037082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G037082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G037082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G037082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((578153273919 : Int) * 1099511627776 - (1156306547837 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G037082F00LogUp - q11EdgeS001G037082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1156306547837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1156306547837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1156306547837 : Int) = (1 : Int) * 1099511627776 * (1156306547837 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G037082F00LogUp - q11EdgeS001G037082F00LogDown) / q11EdgeS001G037082F00LogDown) = N3.frac (1) (1156306547837) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (269409590195980262655697784327534151137491745321628471776781663355534820894280763869251149594324586612799005866065486306961254947891285295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (19572568157834174402469660041304148043082728755473661316467718834151079938673734716468234471618580497085440977848471413371770143895466422547796841787027240255488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (32620946929723624004116100068840246738471214592456102194112864723585133231122891194113724119364300828475734963080785688952950239825777370912994736311712067092480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((13568762395860550209199787251410493910672876662992167864611596470385987132732046883728003542961678959765364925795321922347251653264072296 : Int) * 19572568157834174402469660041304148043082728755473661316467718834151079938673734716468234471618580497085440977848471413371770143895466422547796841787027240255488 - (63976931142780838071367184189564284996307211351595007137923411011042970778641456731614996436245932763739982363019803054603645466454836817581 : Int) * 269409590195980262655697784327534151137491745321628471776781663355534820894280763869251149594324586612799005866065486306961254947891285295) * (32620946929723624004116100068840246738471214592456102194112864723585133231122891194113724119364300828475734963080785688952950239825777370912994736311712067092480 : Int) = (1642947742489089752534475424853099634728517511498430324995954948951122477082302504700330403671972061850228989583250526401282221026986285418917766694398671335989 : Int) * 269409590195980262655697784327534151137491745321628471776781663355534820894280763869251149594324586612799005866065486306961254947891285295 * 19572568157834174402469660041304148043082728755473661316467718834151079938673734716468234471618580497085440977848471413371770143895466422547796841787027240255488 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G037082F00LogY * q11EdgeS001G037082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G037082F00LogY * q11EdgeS001G037082F00LogP6) / ((1 : Rat) - (q11EdgeS001G037082F00LogY ^ 2))))) = N3.frac (1642947742489089752534475424853099634728517511498430324995954948951122477082302504700330403671972061850228989583250526401282221026986285418917766694398671335989) (32620946929723624004116100068840246738471214592456102194112864723585133231122891194113724119364300828475734963080785688952950239825777370912994736311712067092480) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G037082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (32620946929723624004116100068840246738471214592456102194112864723585133231122891194113724119364300828475734963080785688952950239825777370912994736311712067092480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3110975926372873688136682516941094087454911669965372294818197700842393229591645354663250362335615237090657707508162087340636276228502022830295060759707648000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1642947742489089752534475424853099634728517511498430324995954948951122477082302504700330403671972061850228989583250526401282221026986285418917766694398671335989 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 32620946929723624004116100068840246738471214592456102194112864723585133231122891194113724119364300828475734963080785688952950239825777370912994736311712067092480) * (3110975926372873688136682516941094087454911669965372294818197700842393229591645354663250362335615237090657707508162087340636276228502022830295060759707648000000000000000000000 : Int) = (6625776282986611642089225509894794724509176074052189622066622008780628981086548625237220828408901136488909240730089877985366143968424399916661696011316296806127619736340916773 : Int) * 32620946929723624004116100068840246738471214592456102194112864723585133231122891194113724119364300828475734963080785688952950239825777370912994736311712067092480 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G037082F00LogY * q11EdgeS001G037082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G037082F00LogY * q11EdgeS001G037082F00LogP6) / ((1 : Rat) - (q11EdgeS001G037082F00LogY ^ 2))))) + ((q11EdgeS001G037082F00LogK : Rat) * L2.lo)) = N3.frac (6625776282986611642089225509894794724509176074052189622066622008780628981086548625237220828408901136488909240730089877985366143968424399916661696011316296806127619736340916773) (3110975926372873688136682516941094087454911669965372294818197700842393229591645354663250362335615237090657707508162087340636276228502022830295060759707648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (269409590195980262655697784327534151137491745321628471776781663355534820894280763869251149594324586612799005866065486306961254947891285295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (19572568157834174402469660041304148043082728755473661316467718834151079938673734716468234471618580497085440977848471413371770143895466422547796841787027240255488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (97862840789170872012348300206520740215413643777368306582338594170755399693368673582341172358092902485427204889242357066858850719477332112738984208935136201277440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((13568762395860550209199787251410493910672876662992167864611596470385987132732046883728003542961678959765364925795321922347251653264072296 : Int) * 19572568157834174402469660041304148043082728755473661316467718834151079938673734716468234471618580497085440977848471413371770143895466422547796841787027240255488 + (63976931142780838071367184189564284996307211351595007137923411011042970778641456731614996436245932763739982363019803054603645466454836817581 : Int) * 269409590195980262655697784327534151137491745321628471776781663355534820894280763869251149594324586612799005866065486306961254947891285295) * (97862840789170872012348300206520740215413643777368306582338594170755399693368673582341172358092902485427204889242357066858850719477332112738984208935136201277440 : Int) = (4928843227467269258243195585987107284899224376390933824950936960369317502626141624211420918802330752866836933112210906841246486711156886802789754747744382183777 : Int) * 269409590195980262655697784327534151137491745321628471776781663355534820894280763869251149594324586612799005866065486306961254947891285295 * 19572568157834174402469660041304148043082728755473661316467718834151079938673734716468234471618580497085440977848471413371770143895466422547796841787027240255488 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G037082F00LogY * q11EdgeS001G037082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G037082F00LogY * q11EdgeS001G037082F00LogP6) / ((1 : Rat) - (q11EdgeS001G037082F00LogY ^ 2))))) = N3.frac (4928843227467269258243195585987107284899224376390933824950936960369317502626141624211420918802330752866836933112210906841246486711156886802789754747744382183777) (97862840789170872012348300206520740215413643777368306582338594170755399693368673582341172358092902485427204889242357066858850719477332112738984208935136201277440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (97862840789170872012348300206520740215413643777368306582338594170755399693368673582341172358092902485427204889242357066858850719477332112738984208935136201277440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1156306547837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (13980405827024410287478328600931534316487663396766900940334084881536485670481239083191596051156128926489600698463193866694121531353904587534140601276448028753920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((4928843227467269258243195585987107284899224376390933824950936960369317502626141624211420918802330752866836933112210906841246486711156886802789754747744382183777 : Int) * 1156306547837 + (1 : Int) * 97862840789170872012348300206520740215413643777368306582338594170755399693368673582341172358092902485427204889242357066858850719477332112738984208935136201277440) * (13980405827024410287478328600931534316487663396766900940334084881536485670481239083191596051156128926489600698463193866694121531353904587534140601276448028753920 : Int) = (704120461078843321669633955118343256842219141772313564824841890406326846562860760240020100999951128757491607109007147229374487305266494368885053990632473469271 : Int) * 97862840789170872012348300206520740215413643777368306582338594170755399693368673582341172358092902485427204889242357066858850719477332112738984208935136201277440 * 1156306547837 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G037082F00LogY * q11EdgeS001G037082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G037082F00LogY * q11EdgeS001G037082F00LogP6) / ((1 : Rat) - (q11EdgeS001G037082F00LogY ^ 2))))) + ((q11EdgeS001G037082F00LogUp - q11EdgeS001G037082F00LogDown) / q11EdgeS001G037082F00LogDown)) = N3.frac (704120461078843321669633955118343256842219141772313564824841890406326846562860760240020100999951128757491607109007147229374487305266494368885053990632473469271) (13980405827024410287478328600931534316487663396766900940334084881536485670481239083191596051156128926489600698463193866694121531353904587534140601276448028753920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G037082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (13980405827024410287478328600931534316487663396766900940334084881536485670481239083191596051156128926489600698463193866694121531353904587534140601276448028753920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1333275397016945866344292507260468894623533572842302412064941871789597098396419437712821583858120815895996160360640894574558404097929438355840740325588992000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((704120461078843321669633955118343256842219141772313564824841890406326846562860760240020100999951128757491607109007147229374487305266494368885053990632473469271 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 13980405827024410287478328600931534316487663396766900940334084881536485670481239083191596051156128926489600698463193866694121531353904587534140601276448028753920) * (1333275397016945866344292507260468894623533572842302412064941871789597098396419437712821583858120815895996160360640894574558404097929438355840740325588992000000000000000000000 : Int) = (2839618406995415178991565047421318390725749433916513303400805016949486457941796410803028348052905018388865507375464015358646325466410380534259554545709381291642995594656914343 : Int) * 13980405827024410287478328600931534316487663396766900940334084881536485670481239083191596051156128926489600698463193866694121531353904587534140601276448028753920 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G037082F00LogY * q11EdgeS001G037082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G037082F00LogY * q11EdgeS001G037082F00LogP6) / ((1 : Rat) - (q11EdgeS001G037082F00LogY ^ 2))))) + ((q11EdgeS001G037082F00LogUp - q11EdgeS001G037082F00LogDown) / q11EdgeS001G037082F00LogDown)) + ((q11EdgeS001G037082F00LogK : Rat) * L2.hi)) = N3.frac (2839618406995415178991565047421318390725749433916513303400805016949486457941796410803028348052905018388865507375464015358646325466410380534259554545709381291642995594656914343) (1333275397016945866344292507260468894623533572842302412064941871789597098396419437712821583858120815895996160360640894574558404097929438355840740325588992000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (3110975926372873688136682516941094087454911669965372294818197700842393229591645354663250362335615237090657707508162087340636276228502022830295060759707648000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2341746846842 : Int) * 3110975926372873688136682516941094087454911669965372294818197700842393229591645354663250362335615237090657707508162087340636276228502022830295060759707648000000000000000000000 ≤ (6625776282986611642089225509894794724509176074052189622066622008780628981086548625237220828408901136488909240730089877985366143968424399916661696011316296806127619736340916773 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1177272251853107454334015703272875842677001018345732403047983294306919522968350452001092695199016392706483397887151429987544446502545118779078271949681451496545343153371086848 rfl
  have hInt114 : (6625776282986611642089225509894794724509176074052189622066622008780628981086548625237220828408901136488909240730089877985366143968424399916661696011316296806127619736340916773 : Int) * 1099511627776 < ((2341746846842 : Int)+1) * 3110975926372873688136682516941094087454911669965372294818197700842393229591645354663250362335615237090657707508162087340636276228502022830295060759707648000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1933703674519766233802666813668218244777910651619639891770214406535473706623294902662157667136598844384174309621010657353091829725956904051216788810026196503454656846628913151 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G037082F00LogY * q11EdgeS001G037082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G037082F00LogY * q11EdgeS001G037082F00LogP6) / ((1 : Rat) - (q11EdgeS001G037082F00LogY ^ 2))))) + ((q11EdgeS001G037082F00LogK : Rat) * L2.lo))) = N3.frac (2341746846842) 1099511627776 := root129_rdn_cert (2341746846842 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1333275397016945866344292507260468894623533572842302412064941871789597098396419437712821583858120815895996160360640894574558404097929438355840740325588992000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2341746846844 : Int)-1) * 1333275397016945866344292507260468894623533572842302412064941871789597098396419437712821583858120815895996160360640894574558404097929438355840740325588992000000000000000000000 < (2839618406995415178991565047421318390725749433916513303400805016949486457941796410803028348052905018388865507375464015358646325466410380534259554545709381291642995594656914343 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 439058072184189157126696984492162336844354371247171927545746639655904402357106525534349630469206615370772537687356983981487857951311483706802817817479215750020977525331591167 rfl
  have hInt118 : (2839618406995415178991565047421318390725749433916513303400805016949486457941796410803028348052905018388865507375464015358646325466410380534259554545709381291642995594656914343 : Int) * 1099511627776 ≤ (2341746846844 : Int) * 1333275397016945866344292507260468894623533572842302412064941871789597098396419437712821583858120815895996160360640894574558404097929438355840740325588992000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 894217324832756709217595522768306557779179201595130484519195232133692696039312912178471953388914200525223622673283910593070546146617954649037922508109776249979022474668408832 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G037082F00LogY * q11EdgeS001G037082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G037082F00LogY * q11EdgeS001G037082F00LogP6) / ((1 : Rat) - (q11EdgeS001G037082F00LogY ^ 2))))) + ((q11EdgeS001G037082F00LogUp - q11EdgeS001G037082F00LogDown) / q11EdgeS001G037082F00LogDown)) + ((q11EdgeS001G037082F00LogK : Rat) * L2.hi))) = N3.frac (2341746846844) 1099511627776 := root129_rup_cert (2341746846844 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G037082F00LogPositive.lo = N3.frac (1170873423421) (549755813888) := rfl
  have hBridge121 : q11EdgeS001G037082F00LogPositive.hi = N3.frac (585436711711) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2341746846842 : Int) * 549755813888 = (1170873423421 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G037082F00LogY * q11EdgeS001G037082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G037082F00LogY * q11EdgeS001G037082F00LogP6) / ((1 : Rat) - (q11EdgeS001G037082F00LogY ^ 2))))) + ((q11EdgeS001G037082F00LogK : Rat) * L2.lo))) = q11EdgeS001G037082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2341746846844 : Int) * 274877906944 = (585436711711 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G037082F00LogY * q11EdgeS001G037082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G037082F00LogY * q11EdgeS001G037082F00LogP6) / ((1 : Rat) - (q11EdgeS001G037082F00LogY ^ 2))))) + ((q11EdgeS001G037082F00LogUp - q11EdgeS001G037082F00LogDown) / q11EdgeS001G037082F00LogDown)) + ((q11EdgeS001G037082F00LogK : Rat) * L2.hi))) = q11EdgeS001G037082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G037082F00LogValue : QI := ⟨((1170873423421 : Rat) / 549755813888), ((585436711711 : Rat) / 274877906944)⟩
theorem q11EdgeS001G037082F00LogValue_exact : logI q11EdgeS001G037082F00LogArgument = q11EdgeS001G037082F00LogValue := by
  refine q11LogI082_exact q11EdgeS001G037082F00LogArgument q11EdgeS001G037082F00LogK q11EdgeS001G037082F00LogPositive q11EdgeS001G037082F00LogValue q11EdgeS001G037082F00LogK_exact q11EdgeS001G037082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082F00LogArgument = N3.frac (51714701216417560803172780008819061594521) (6146825361834258508822600571388025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6146825361834258508822600571388025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6146825361834258508822600571388024999999 rfl
  have hInt7 : (0 : Int) * 6146825361834258508822600571388025000000 < (51714701216417560803172780008819061594521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51714701216417560803172780008819061594520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G037082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G037082F00LogPositive.lo = N3.frac (1170873423421) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G037082F00LogPositive.hi = N3.frac (585436711711) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G037082F00LogValue.lo = N3.frac (1170873423421) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G037082F00LogValue.hi = N3.frac (585436711711) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1170873423421 : Int) * 549755813888 = (1170873423421 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G037082F00LogPositive.lo = q11EdgeS001G037082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (585436711711 : Int) * 274877906944 = (585436711711 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G037082F00LogPositive.hi = q11EdgeS001G037082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G037082F00AtanMagnitude : Rat := ((75719762326887310487 : Rat) / 3549014806250000000)
def q11EdgeS001G037082F00AtanReduced : Rat := ((3549014806250000000 : Rat) / 75719762326887310487)
def q11EdgeS001G037082F00AtanRatio : Rat := ((3549014806250000000 : Rat) / 75719762326887310487)
def q11EdgeS001G037082F00AtanDown : Rat := ((51534539025 : Rat) / 1099511627776)
def q11EdgeS001G037082F00AtanUp : Rat := ((25767269513 : Rat) / 549755813888)
def q11EdgeS001G037082F00AtanIndex : Nat := 0
theorem q11EdgeS001G037082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G037082F00AtanArgument = q11EdgeS001G037082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G037082F00AtanArgument = N3.frac (75719762326887310487) (3549014806250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3549014806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3549014806249999999 rfl
  have hInt5 : (0 : Int) * 3549014806250000000 ≤ (75719762326887310487 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 75719762326887310487 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G037082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G037082F00AtanMagnitude = N3.frac (75719762326887310487) (3549014806250000000) := rfl
  have hInt8 : (3549014806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3549014806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (75719762326887310487 : Int) * 3549014806250000000 = (75719762326887310487 : Int) * 3549014806250000000 := rfl
  have hBridge11 : q11EdgeS001G037082F00AtanArgument = q11EdgeS001G037082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G037082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G037082F00AtanMagnitude = q11EdgeS001G037082F00AtanReduced := by
  have hBridge1 : q11EdgeS001G037082F00AtanMagnitude = N3.frac (75719762326887310487) (3549014806250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3549014806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3549014806249999999 rfl
  have hInt5 : (1 : Int) * 3549014806250000000 < (75719762326887310487 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72170747520637310486 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G037082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3549014806250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (75719762326887310487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (75719762326887310487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3549014806250000000 * (75719762326887310487 : Int) = (3549014806250000000 : Int) * 1 * (75719762326887310487 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G037082F00AtanMagnitude) = N3.frac (3549014806250000000) (75719762326887310487) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G037082F00AtanReduced = N3.frac (3549014806250000000) (75719762326887310487) := rfl
  have hInt14 : (75719762326887310487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (75719762326887310487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3549014806250000000 : Int) * 75719762326887310487 = (3549014806250000000 : Int) * 75719762326887310487 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G037082F00AtanMagnitude) = q11EdgeS001G037082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G037082F00AtanIndex_exact : atIdx q11EdgeS001G037082F00AtanReduced = q11EdgeS001G037082F00AtanIndex := by
  have hBridge1 : q11EdgeS001G037082F00AtanReduced = N3.frac (3549014806250000000) (75719762326887310487) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (75719762326887310487 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75719762326887310486 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3549014806250000000 : Int) * 8 < (1 : Int) * 75719762326887310487 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47327643876887310486 rfl
  have hBridge13 : q11EdgeS001G037082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G037082F00AtanIndex]
theorem q11EdgeS001G037082F00AtanRatio_exact : (q11EdgeS001G037082F00AtanReduced - (q11EdgeS001G037082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G037082F00AtanReduced * ((q11EdgeS001G037082F00AtanIndex : Rat) / 4)) = q11EdgeS001G037082F00AtanRatio := by
  have hBridge1 : q11EdgeS001G037082F00AtanReduced = N3.frac (3549014806250000000) (75719762326887310487) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G037082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G037082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G037082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G037082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (75719762326887310487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75719762326887310487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3549014806250000000 : Int) * 1 - (0 : Int) * 75719762326887310487) * (75719762326887310487 : Int) = (3549014806250000000 : Int) * 75719762326887310487 * 1 := rfl
  have hBridge16 : (q11EdgeS001G037082F00AtanReduced - ((q11EdgeS001G037082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (3549014806250000000) (75719762326887310487) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (75719762326887310487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3549014806250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 75719762326887310487 * 1 := rfl
  have hBridge22 : (q11EdgeS001G037082F00AtanReduced * ((q11EdgeS001G037082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G037082F00AtanReduced * ((q11EdgeS001G037082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (75719762326887310487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (75719762326887310487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3549014806250000000 : Int) * 1 * (75719762326887310487 : Int) = (3549014806250000000 : Int) * 75719762326887310487 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G037082F00AtanReduced - ((q11EdgeS001G037082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G037082F00AtanReduced * ((q11EdgeS001G037082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3549014806250000000) (75719762326887310487) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G037082F00AtanRatio = N3.frac (3549014806250000000) (75719762326887310487) := rfl
  have hInt35 : (75719762326887310487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (75719762326887310487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3549014806250000000 : Int) * 75719762326887310487 = (3549014806250000000 : Int) * 75719762326887310487 := rfl
  have hBridge38 : ((q11EdgeS001G037082F00AtanReduced - ((q11EdgeS001G037082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G037082F00AtanReduced * ((q11EdgeS001G037082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G037082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G037082F00AtanDown_exact : rdn q11EdgeS001G037082F00AtanRatio = q11EdgeS001G037082F00AtanDown := by
  have hBridge1 : q11EdgeS001G037082F00AtanRatio = N3.frac (3549014806250000000) (75719762326887310487) := rfl
  have hInt2 : 0 < (75719762326887310487 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (51534539025 : Int) * 75719762326887310487 ≤ (3549014806250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22363849330406744825 rfl
  have hInt4 : (3549014806250000000 : Int) * 1099511627776 < ((51534539025 : Int)+1) * 75719762326887310487 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53355912996480565661 rfl
  have hBridge5 : (rdn q11EdgeS001G037082F00AtanRatio) = N3.frac (51534539025) 1099511627776 := root129_rdn_cert (51534539025 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G037082F00AtanDown = N3.frac (51534539025) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (51534539025 : Int) * 1099511627776 = (51534539025 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G037082F00AtanRatio) = q11EdgeS001G037082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G037082F00AtanUp_exact : rup q11EdgeS001G037082F00AtanRatio = q11EdgeS001G037082F00AtanUp := by
  have hBridge1 : q11EdgeS001G037082F00AtanRatio = N3.frac (3549014806250000000) (75719762326887310487) := rfl
  have hInt2 : 0 < (75719762326887310487 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((51534539026 : Int)-1) * 75719762326887310487 < (3549014806250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22363849330406744824 rfl
  have hInt4 : (3549014806250000000 : Int) * 1099511627776 ≤ (51534539026 : Int) * 75719762326887310487 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53355912996480565662 rfl
  have hBridge5 : (rup q11EdgeS001G037082F00AtanRatio) = N3.frac (51534539026) 1099511627776 := root129_rup_cert (51534539026 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G037082F00AtanUp = N3.frac (25767269513) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (51534539026 : Int) * 549755813888 = (25767269513 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G037082F00AtanRatio) = q11EdgeS001G037082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G037082F00AtanH0 : Rat := ((198687831055825987500869388352831552613994949694080141666759228630729176182935150700465429015522263371656404991650802215577 : Rat) / (77 * 2 ^ 400))
def q11EdgeS001G037082F00AtanH1 : Rat := ((164254552122514789136937143242745904532205323786228678474533018930231152789232586156396827203747477 : Rat) / (231 * 2 ^ 320))
def q11EdgeS001G037082F00AtanH2 : Rat := ((135834107312876542223908764063355823015815618461173350801106294032647250877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G037082F00AtanH3 : Rat := ((16049098269347332954788071301686922388381339527111 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G037082F00AtanH4 : Rat := ((13274281737348247690212311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G037082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G037082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G037082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G037082F00AtanP1 : Rat := ((2655808712519247950625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G037082F00AtanP2 : Rat := ((7053319917493145406185660124228262437890625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G037082F00AtanP3 : Rat := ((18732268489063838682291464687043458876940588958704373379150390625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G037082F00AtanP4 : Rat := ((49749321858505511520095935499665815125669425075100947939536235212426771435699462890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G037082F00AtanP5 : Rat := ((132124682433743202215099651657879687910927893822858327618746936649443196787943943959514813194370269775390625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G037082F00AtanP6 : Rat := ((350897882746374029794339447918877573155188791999122027641285112272652515164272026914807691783019026543779177446424961090087890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G037082F00AtanH6_exact : hsum (-q11EdgeS001G037082F00AtanDown ^ 2) 6 0 = q11EdgeS001G037082F00AtanH6 := by
  have hBridge1 : q11EdgeS001G037082F00AtanDown = N3.frac (51534539025) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51534539025 : Int) * (51534539025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2655808712519247950625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082F00AtanDown * q11EdgeS001G037082F00AtanDown) = N3.frac (2655808712519247950625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F00AtanDown ^ 2) = (q11EdgeS001G037082F00AtanDown * q11EdgeS001G037082F00AtanDown) := pow_two q11EdgeS001G037082F00AtanDown
  have hBridge8 : (q11EdgeS001G037082F00AtanDown ^ 2) = N3.frac (2655808712519247950625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082F00AtanDown ^ 2)) = N3.frac (-2655808712519247950625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2655808712519247950625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G037082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G037082F00AtanH5_exact : hsum (-q11EdgeS001G037082F00AtanDown ^ 2) 5 1 = q11EdgeS001G037082F00AtanH5 := by
  have hBridge1 : q11EdgeS001G037082F00AtanDown = N3.frac (51534539025) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51534539025 : Int) * (51534539025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2655808712519247950625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082F00AtanDown * q11EdgeS001G037082F00AtanDown) = N3.frac (2655808712519247950625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F00AtanDown ^ 2) = (q11EdgeS001G037082F00AtanDown * q11EdgeS001G037082F00AtanDown) := pow_two q11EdgeS001G037082F00AtanDown
  have hBridge8 : (q11EdgeS001G037082F00AtanDown ^ 2) = N3.frac (2655808712519247950625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082F00AtanDown ^ 2)) = N3.frac (-2655808712519247950625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2655808712519247950625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2655808712519247950625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G037082F00AtanDown ^ 2)) * q11EdgeS001G037082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G037082F00AtanDown ^ 2)) * q11EdgeS001G037082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G037082F00AtanDown ^ 2)) * q11EdgeS001G037082F00AtanH6)) = q11EdgeS001G037082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082F00AtanDown ^ 2) 5 0 q11EdgeS001G037082F00AtanH6 q11EdgeS001G037082F00AtanH5 q11EdgeS001G037082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d09bb3f99ac35e35 : q11EdgeS001G037082F00AtanH4 = N3.frac (13274281737348247690212311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G037082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F00AtanH4_exact : hsum (-q11EdgeS001G037082F00AtanDown ^ 2) 4 2 = q11EdgeS001G037082F00AtanH4 := by
  have hBridge1 : q11EdgeS001G037082F00AtanDown = N3.frac (51534539025) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51534539025 : Int) * (51534539025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2655808712519247950625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082F00AtanDown * q11EdgeS001G037082F00AtanDown) = N3.frac (2655808712519247950625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F00AtanDown ^ 2) = (q11EdgeS001G037082F00AtanDown * q11EdgeS001G037082F00AtanDown) := pow_two q11EdgeS001G037082F00AtanDown
  have hBridge8 : (q11EdgeS001G037082F00AtanDown ^ 2) = N3.frac (2655808712519247950625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082F00AtanDown ^ 2)) = N3.frac (-2655808712519247950625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2655808712519247950625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082F00AtanH4 = N3.frac (13274281737348247690212311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d09bb3f99ac35e35
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2655808712519247950625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2655808712519247950625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G037082F00AtanDown ^ 2)) * q11EdgeS001G037082F00AtanH5) = N3.frac (-2655808712519247950625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2655808712519247950625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13274281737348247690212311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G037082F00AtanDown ^ 2)) * q11EdgeS001G037082F00AtanH5)) = N3.frac (13274281737348247690212311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13274281737348247690212311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13274281737348247690212311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G037082F00AtanDown ^ 2)) * q11EdgeS001G037082F00AtanH5)) = q11EdgeS001G037082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082F00AtanDown ^ 2) 4 1 q11EdgeS001G037082F00AtanH5 q11EdgeS001G037082F00AtanH4 q11EdgeS001G037082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_327b01df86bb4acf : q11EdgeS001G037082F00AtanH3 = N3.frac (16049098269347332954788071301686922388381339527111) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G037082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F00AtanH3_exact : hsum (-q11EdgeS001G037082F00AtanDown ^ 2) 3 3 = q11EdgeS001G037082F00AtanH3 := by
  have hBridge1 : q11EdgeS001G037082F00AtanDown = N3.frac (51534539025) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51534539025 : Int) * (51534539025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2655808712519247950625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082F00AtanDown * q11EdgeS001G037082F00AtanDown) = N3.frac (2655808712519247950625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F00AtanDown ^ 2) = (q11EdgeS001G037082F00AtanDown * q11EdgeS001G037082F00AtanDown) := pow_two q11EdgeS001G037082F00AtanDown
  have hBridge8 : (q11EdgeS001G037082F00AtanDown ^ 2) = N3.frac (2655808712519247950625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082F00AtanDown ^ 2)) = N3.frac (-2655808712519247950625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2655808712519247950625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082F00AtanH3 = N3.frac (16049098269347332954788071301686922388381339527111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_327b01df86bb4acf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082F00AtanH4 = N3.frac (13274281737348247690212311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d09bb3f99ac35e35
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2655808712519247950625 : Int) * (13274281737348247690212311 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-3917105898942735064637408313170118261988349375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082F00AtanDown ^ 2)) * q11EdgeS001G037082F00AtanH4) = N3.frac (-3917105898942735064637408313170118261988349375) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-3917105898942735064637408313170118261988349375 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16049098269347332954788071301686922388381339527111 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G037082F00AtanDown ^ 2)) * q11EdgeS001G037082F00AtanH4)) = N3.frac (16049098269347332954788071301686922388381339527111) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16049098269347332954788071301686922388381339527111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16049098269347332954788071301686922388381339527111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G037082F00AtanDown ^ 2)) * q11EdgeS001G037082F00AtanH4)) = q11EdgeS001G037082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082F00AtanDown ^ 2) 3 2 q11EdgeS001G037082F00AtanH4 q11EdgeS001G037082F00AtanH3 q11EdgeS001G037082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_df10ffb7398a253e : q11EdgeS001G037082F00AtanH2 = N3.frac (135834107312876542223908764063355823015815618461173350801106294032647250877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G037082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F00AtanH2_exact : hsum (-q11EdgeS001G037082F00AtanDown ^ 2) 2 4 = q11EdgeS001G037082F00AtanH2 := by
  have hBridge1 : q11EdgeS001G037082F00AtanDown = N3.frac (51534539025) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51534539025 : Int) * (51534539025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2655808712519247950625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082F00AtanDown * q11EdgeS001G037082F00AtanDown) = N3.frac (2655808712519247950625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F00AtanDown ^ 2) = (q11EdgeS001G037082F00AtanDown * q11EdgeS001G037082F00AtanDown) := pow_two q11EdgeS001G037082F00AtanDown
  have hBridge8 : (q11EdgeS001G037082F00AtanDown ^ 2) = N3.frac (2655808712519247950625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082F00AtanDown ^ 2)) = N3.frac (-2655808712519247950625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2655808712519247950625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082F00AtanH2 = N3.frac (135834107312876542223908764063355823015815618461173350801106294032647250877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_df10ffb7398a253e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082F00AtanH3 = N3.frac (16049098269347332954788071301686922388381339527111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_327b01df86bb4acf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2655808712519247950625 : Int) * (16049098269347332954788071301686922388381339527111 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-42623335011810230801028698769780540580128319649861794851476693376894375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082F00AtanDown ^ 2)) * q11EdgeS001G037082F00AtanH3) = N3.frac (-42623335011810230801028698769780540580128319649861794851476693376894375) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-42623335011810230801028698769780540580128319649861794851476693376894375 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135834107312876542223908764063355823015815618461173350801106294032647250877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G037082F00AtanDown ^ 2)) * q11EdgeS001G037082F00AtanH3)) = N3.frac (135834107312876542223908764063355823015815618461173350801106294032647250877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135834107312876542223908764063355823015815618461173350801106294032647250877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135834107312876542223908764063355823015815618461173350801106294032647250877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G037082F00AtanDown ^ 2)) * q11EdgeS001G037082F00AtanH3)) = q11EdgeS001G037082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082F00AtanDown ^ 2) 2 3 q11EdgeS001G037082F00AtanH3 q11EdgeS001G037082F00AtanH2 q11EdgeS001G037082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8ad47c47cdc57928 : q11EdgeS001G037082F00AtanH1 = N3.frac (164254552122514789136937143242745904532205323786228678474533018930231152789232586156396827203747477) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G037082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F00AtanH1_exact : hsum (-q11EdgeS001G037082F00AtanDown ^ 2) 1 5 = q11EdgeS001G037082F00AtanH1 := by
  have hBridge1 : q11EdgeS001G037082F00AtanDown = N3.frac (51534539025) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51534539025 : Int) * (51534539025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2655808712519247950625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082F00AtanDown * q11EdgeS001G037082F00AtanDown) = N3.frac (2655808712519247950625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F00AtanDown ^ 2) = (q11EdgeS001G037082F00AtanDown * q11EdgeS001G037082F00AtanDown) := pow_two q11EdgeS001G037082F00AtanDown
  have hBridge8 : (q11EdgeS001G037082F00AtanDown ^ 2) = N3.frac (2655808712519247950625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082F00AtanDown ^ 2)) = N3.frac (-2655808712519247950625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2655808712519247950625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082F00AtanH1 = N3.frac (164254552122514789136937143242745904532205323786228678474533018930231152789232586156396827203747477) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8ad47c47cdc57928
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082F00AtanH2 = N3.frac (135834107312876542223908764063355823015815618461173350801106294032647250877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_df10ffb7398a253e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2655808712519247950625 : Int) * (135834107312876542223908764063355823015815618461173350801106294032647250877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-72149881131762402493176044103202764067641478411194937129728290693255365292245398457084496789625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082F00AtanDown ^ 2)) * q11EdgeS001G037082F00AtanH2) = N3.frac (-72149881131762402493176044103202764067641478411194937129728290693255365292245398457084496789625) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-72149881131762402493176044103202764067641478411194937129728290693255365292245398457084496789625 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (164254552122514789136937143242745904532205323786228678474533018930231152789232586156396827203747477 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G037082F00AtanDown ^ 2)) * q11EdgeS001G037082F00AtanH2)) = N3.frac (164254552122514789136937143242745904532205323786228678474533018930231152789232586156396827203747477) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (164254552122514789136937143242745904532205323786228678474533018930231152789232586156396827203747477 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (164254552122514789136937143242745904532205323786228678474533018930231152789232586156396827203747477 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G037082F00AtanDown ^ 2)) * q11EdgeS001G037082F00AtanH2)) = q11EdgeS001G037082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082F00AtanDown ^ 2) 1 4 q11EdgeS001G037082F00AtanH2 q11EdgeS001G037082F00AtanH1 q11EdgeS001G037082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_84caac77b1e9611a : q11EdgeS001G037082F00AtanH0 = N3.frac (198687831055825987500869388352831552613994949694080141666759228630729176182935150700465429015522263371656404991650802215577) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G037082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F00AtanH0_exact : hsum (-q11EdgeS001G037082F00AtanDown ^ 2) 0 6 = q11EdgeS001G037082F00AtanH0 := by
  have hBridge1 : q11EdgeS001G037082F00AtanDown = N3.frac (51534539025) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51534539025 : Int) * (51534539025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2655808712519247950625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082F00AtanDown * q11EdgeS001G037082F00AtanDown) = N3.frac (2655808712519247950625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F00AtanDown ^ 2) = (q11EdgeS001G037082F00AtanDown * q11EdgeS001G037082F00AtanDown) := pow_two q11EdgeS001G037082F00AtanDown
  have hBridge8 : (q11EdgeS001G037082F00AtanDown ^ 2) = N3.frac (2655808712519247950625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082F00AtanDown ^ 2)) = N3.frac (-2655808712519247950625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2655808712519247950625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082F00AtanH0 = N3.frac (198687831055825987500869388352831552613994949694080141666759228630729176182935150700465429015522263371656404991650802215577) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_84caac77b1e9611a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082F00AtanH1 = N3.frac (164254552122514789136937143242745904532205323786228678474533018930231152789232586156396827203747477) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8ad47c47cdc57928
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2655808712519247950625 : Int) * (164254552122514789136937143242745904532205323786228678474533018930231152789232586156396827203747477 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-145409556865973902636387891400361709392396353770068821201541822900690712361621286017263187048349648908139250250754774375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082F00AtanDown ^ 2)) * q11EdgeS001G037082F00AtanH1) = N3.frac (-145409556865973902636387891400361709392396353770068821201541822900690712361621286017263187048349648908139250250754774375) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-145409556865973902636387891400361709392396353770068821201541822900690712361621286017263187048349648908139250250754774375 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198687831055825987500869388352831552613994949694080141666759228630729176182935150700465429015522263371656404991650802215577 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G037082F00AtanDown ^ 2)) * q11EdgeS001G037082F00AtanH1)) = N3.frac (198687831055825987500869388352831552613994949694080141666759228630729176182935150700465429015522263371656404991650802215577) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198687831055825987500869388352831552613994949694080141666759228630729176182935150700465429015522263371656404991650802215577 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198687831055825987500869388352831552613994949694080141666759228630729176182935150700465429015522263371656404991650802215577 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G037082F00AtanDown ^ 2)) * q11EdgeS001G037082F00AtanH1)) = q11EdgeS001G037082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082F00AtanDown ^ 2) 0 5 q11EdgeS001G037082F00AtanH1 q11EdgeS001G037082F00AtanH0 q11EdgeS001G037082F00AtanH1_exact hBridge33
theorem q11EdgeS001G037082F00AtanP0_exact : (q11EdgeS001G037082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G037082F00AtanP0 := by
  have hBridge1 : q11EdgeS001G037082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G037082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5ce9856cf9d28532 : q11EdgeS001G037082F00AtanP1 = N3.frac (2655808712519247950625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G037082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F00AtanP1_exact : (q11EdgeS001G037082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G037082F00AtanP1 := by
  have hBridge1 : q11EdgeS001G037082F00AtanP1 = N3.frac (2655808712519247950625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5ce9856cf9d28532
  have hBridge2 : q11EdgeS001G037082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G037082F00AtanDown = N3.frac (51534539025) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51534539025 : Int) * (51534539025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2655808712519247950625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G037082F00AtanDown * q11EdgeS001G037082F00AtanDown) = N3.frac (2655808712519247950625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082F00AtanDown ^ 2) = (q11EdgeS001G037082F00AtanDown * q11EdgeS001G037082F00AtanDown) := pow_two q11EdgeS001G037082F00AtanDown
  have hBridge10 : (q11EdgeS001G037082F00AtanDown ^ 2) = N3.frac (2655808712519247950625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2655808712519247950625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2655808712519247950625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082F00AtanP0 * (q11EdgeS001G037082F00AtanDown ^ 2)) = N3.frac (2655808712519247950625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2655808712519247950625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2655808712519247950625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082F00AtanP0 * (q11EdgeS001G037082F00AtanDown ^ 2)) = q11EdgeS001G037082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082F00AtanDown ^ 2) 0 q11EdgeS001G037082F00AtanP0 q11EdgeS001G037082F00AtanP1 q11EdgeS001G037082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_da10922c2517a37a : q11EdgeS001G037082F00AtanP2 = N3.frac (7053319917493145406185660124228262437890625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G037082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F00AtanP2_exact : (q11EdgeS001G037082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G037082F00AtanP2 := by
  have hBridge1 : q11EdgeS001G037082F00AtanP2 = N3.frac (7053319917493145406185660124228262437890625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_da10922c2517a37a
  have hBridge2 : q11EdgeS001G037082F00AtanP1 = N3.frac (2655808712519247950625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5ce9856cf9d28532
  have hBridge3 : q11EdgeS001G037082F00AtanDown = N3.frac (51534539025) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51534539025 : Int) * (51534539025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2655808712519247950625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G037082F00AtanDown * q11EdgeS001G037082F00AtanDown) = N3.frac (2655808712519247950625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082F00AtanDown ^ 2) = (q11EdgeS001G037082F00AtanDown * q11EdgeS001G037082F00AtanDown) := pow_two q11EdgeS001G037082F00AtanDown
  have hBridge10 : (q11EdgeS001G037082F00AtanDown ^ 2) = N3.frac (2655808712519247950625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2655808712519247950625 : Int) * (2655808712519247950625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (7053319917493145406185660124228262437890625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082F00AtanP1 * (q11EdgeS001G037082F00AtanDown ^ 2)) = N3.frac (7053319917493145406185660124228262437890625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7053319917493145406185660124228262437890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (7053319917493145406185660124228262437890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082F00AtanP1 * (q11EdgeS001G037082F00AtanDown ^ 2)) = q11EdgeS001G037082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082F00AtanDown ^ 2) 1 q11EdgeS001G037082F00AtanP1 q11EdgeS001G037082F00AtanP2 q11EdgeS001G037082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2ea4dc516716e649 : q11EdgeS001G037082F00AtanP3 = N3.frac (18732268489063838682291464687043458876940588958704373379150390625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G037082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F00AtanP3_exact : (q11EdgeS001G037082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G037082F00AtanP3 := by
  have hBridge1 : q11EdgeS001G037082F00AtanP3 = N3.frac (18732268489063838682291464687043458876940588958704373379150390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2ea4dc516716e649
  have hBridge2 : q11EdgeS001G037082F00AtanP2 = N3.frac (7053319917493145406185660124228262437890625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_da10922c2517a37a
  have hBridge3 : q11EdgeS001G037082F00AtanDown = N3.frac (51534539025) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51534539025 : Int) * (51534539025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2655808712519247950625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G037082F00AtanDown * q11EdgeS001G037082F00AtanDown) = N3.frac (2655808712519247950625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082F00AtanDown ^ 2) = (q11EdgeS001G037082F00AtanDown * q11EdgeS001G037082F00AtanDown) := pow_two q11EdgeS001G037082F00AtanDown
  have hBridge10 : (q11EdgeS001G037082F00AtanDown ^ 2) = N3.frac (2655808712519247950625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7053319917493145406185660124228262437890625 : Int) * (2655808712519247950625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (18732268489063838682291464687043458876940588958704373379150390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082F00AtanP2 * (q11EdgeS001G037082F00AtanDown ^ 2)) = N3.frac (18732268489063838682291464687043458876940588958704373379150390625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18732268489063838682291464687043458876940588958704373379150390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (18732268489063838682291464687043458876940588958704373379150390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082F00AtanP2 * (q11EdgeS001G037082F00AtanDown ^ 2)) = q11EdgeS001G037082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082F00AtanDown ^ 2) 2 q11EdgeS001G037082F00AtanP2 q11EdgeS001G037082F00AtanP3 q11EdgeS001G037082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_986c3355e86e88f6 : q11EdgeS001G037082F00AtanP4 = N3.frac (49749321858505511520095935499665815125669425075100947939536235212426771435699462890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G037082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F00AtanP4_exact : (q11EdgeS001G037082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G037082F00AtanP4 := by
  have hBridge1 : q11EdgeS001G037082F00AtanP4 = N3.frac (49749321858505511520095935499665815125669425075100947939536235212426771435699462890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_986c3355e86e88f6
  have hBridge2 : q11EdgeS001G037082F00AtanP3 = N3.frac (18732268489063838682291464687043458876940588958704373379150390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2ea4dc516716e649
  have hBridge3 : q11EdgeS001G037082F00AtanDown = N3.frac (51534539025) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51534539025 : Int) * (51534539025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2655808712519247950625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G037082F00AtanDown * q11EdgeS001G037082F00AtanDown) = N3.frac (2655808712519247950625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082F00AtanDown ^ 2) = (q11EdgeS001G037082F00AtanDown * q11EdgeS001G037082F00AtanDown) := pow_two q11EdgeS001G037082F00AtanDown
  have hBridge10 : (q11EdgeS001G037082F00AtanDown ^ 2) = N3.frac (2655808712519247950625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18732268489063838682291464687043458876940588958704373379150390625 : Int) * (2655808712519247950625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (49749321858505511520095935499665815125669425075100947939536235212426771435699462890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082F00AtanP3 * (q11EdgeS001G037082F00AtanDown ^ 2)) = N3.frac (49749321858505511520095935499665815125669425075100947939536235212426771435699462890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49749321858505511520095935499665815125669425075100947939536235212426771435699462890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (49749321858505511520095935499665815125669425075100947939536235212426771435699462890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082F00AtanP3 * (q11EdgeS001G037082F00AtanDown ^ 2)) = q11EdgeS001G037082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082F00AtanDown ^ 2) 3 q11EdgeS001G037082F00AtanP3 q11EdgeS001G037082F00AtanP4 q11EdgeS001G037082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f86b5056c8dc4140 : q11EdgeS001G037082F00AtanP5 = N3.frac (132124682433743202215099651657879687910927893822858327618746936649443196787943943959514813194370269775390625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G037082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F00AtanP5_exact : (q11EdgeS001G037082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G037082F00AtanP5 := by
  have hBridge1 : q11EdgeS001G037082F00AtanP5 = N3.frac (132124682433743202215099651657879687910927893822858327618746936649443196787943943959514813194370269775390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f86b5056c8dc4140
  have hBridge2 : q11EdgeS001G037082F00AtanP4 = N3.frac (49749321858505511520095935499665815125669425075100947939536235212426771435699462890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_986c3355e86e88f6
  have hBridge3 : q11EdgeS001G037082F00AtanDown = N3.frac (51534539025) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51534539025 : Int) * (51534539025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2655808712519247950625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G037082F00AtanDown * q11EdgeS001G037082F00AtanDown) = N3.frac (2655808712519247950625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082F00AtanDown ^ 2) = (q11EdgeS001G037082F00AtanDown * q11EdgeS001G037082F00AtanDown) := pow_two q11EdgeS001G037082F00AtanDown
  have hBridge10 : (q11EdgeS001G037082F00AtanDown ^ 2) = N3.frac (2655808712519247950625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (49749321858505511520095935499665815125669425075100947939536235212426771435699462890625 : Int) * (2655808712519247950625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (132124682433743202215099651657879687910927893822858327618746936649443196787943943959514813194370269775390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082F00AtanP4 * (q11EdgeS001G037082F00AtanDown ^ 2)) = N3.frac (132124682433743202215099651657879687910927893822858327618746936649443196787943943959514813194370269775390625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (132124682433743202215099651657879687910927893822858327618746936649443196787943943959514813194370269775390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (132124682433743202215099651657879687910927893822858327618746936649443196787943943959514813194370269775390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082F00AtanP4 * (q11EdgeS001G037082F00AtanDown ^ 2)) = q11EdgeS001G037082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082F00AtanDown ^ 2) 4 q11EdgeS001G037082F00AtanP4 q11EdgeS001G037082F00AtanP5 q11EdgeS001G037082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_94602f8d34e2c0c6 : q11EdgeS001G037082F00AtanP6 = N3.frac (350897882746374029794339447918877573155188791999122027641285112272652515164272026914807691783019026543779177446424961090087890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G037082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F00AtanP6_exact : (q11EdgeS001G037082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G037082F00AtanP6 := by
  have hBridge1 : q11EdgeS001G037082F00AtanP6 = N3.frac (350897882746374029794339447918877573155188791999122027641285112272652515164272026914807691783019026543779177446424961090087890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_94602f8d34e2c0c6
  have hBridge2 : q11EdgeS001G037082F00AtanP5 = N3.frac (132124682433743202215099651657879687910927893822858327618746936649443196787943943959514813194370269775390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f86b5056c8dc4140
  have hBridge3 : q11EdgeS001G037082F00AtanDown = N3.frac (51534539025) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51534539025 : Int) * (51534539025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2655808712519247950625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G037082F00AtanDown * q11EdgeS001G037082F00AtanDown) = N3.frac (2655808712519247950625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082F00AtanDown ^ 2) = (q11EdgeS001G037082F00AtanDown * q11EdgeS001G037082F00AtanDown) := pow_two q11EdgeS001G037082F00AtanDown
  have hBridge10 : (q11EdgeS001G037082F00AtanDown ^ 2) = N3.frac (2655808712519247950625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (132124682433743202215099651657879687910927893822858327618746936649443196787943943959514813194370269775390625 : Int) * (2655808712519247950625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (350897882746374029794339447918877573155188791999122027641285112272652515164272026914807691783019026543779177446424961090087890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082F00AtanP5 * (q11EdgeS001G037082F00AtanDown ^ 2)) = N3.frac (350897882746374029794339447918877573155188791999122027641285112272652515164272026914807691783019026543779177446424961090087890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (350897882746374029794339447918877573155188791999122027641285112272652515164272026914807691783019026543779177446424961090087890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (350897882746374029794339447918877573155188791999122027641285112272652515164272026914807691783019026543779177446424961090087890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082F00AtanP5 * (q11EdgeS001G037082F00AtanDown ^ 2)) = q11EdgeS001G037082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082F00AtanDown ^ 2) 5 q11EdgeS001G037082F00AtanP5 q11EdgeS001G037082F00AtanP6 q11EdgeS001G037082F00AtanP5_exact hBridge19
def q11EdgeS001G037082F00AtanSeries : QI := ⟨((160920980452590890965708158412239593128015504140726635294502239124479683130302195518266605943057355932383323716129971058725844289043286502662970346973647690275 : Rat) / (1001 * 2 ^ 520)), ((160920980455715764049412003992017110770204910055123086541668729354779431726295385842068883710425265082129009933834499600414801547220428547129042695040341812701 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS001G037082F00AtanShifted : QI := ⟨((160920980452590890965708158412239593128015504140726635294502239124479683130302195518266605943057355932383323716129971058725844289043286502662970346973647690275 : Rat) / (1001 * 2 ^ 520)), ((160920980455715764049412003992017110770204910055123086541668729354779431726295385842068883710425265082129009933834499600414801547220428547129042695040341812701 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS001G037082F00AtanPositive : QI := ⟨((499350556695969329211361811616018317623293449551337134741173425438702027263599999402288047229310001513224985224305673347524725656878410195488793111982697497750268368043999923 : Rat) / (95462799072265625 * 2 ^ 520)), ((499350556696267340333195899152282200112872804091599131751727095565512899378067890631003381128218668450116769102485206215482760294084900034251455057615249170072252325887638861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G037082F00AtanValue : QI := ⟨((104725748443 : Rat) / 68719476736), ((837805987545 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_ee8033bce1e9be57 : q11EdgeS001G037082F00AtanSeries.lo = N3.frac (160920980452590890965708158412239593128015504140726635294502239124479683130302195518266605943057355932383323716129971058725844289043286502662970346973647690275) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G037082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ebd5348056740095 : q11EdgeS001G037082F00AtanSeries.hi = N3.frac (160920980455715764049412003992017110770204910055123086541668729354779431726295385842068883710425265082129009933834499600414801547220428547129042695040341812701) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G037082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F00AtanSeries_exact : atser q11EdgeS001G037082F00AtanRatio = q11EdgeS001G037082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G037082F00AtanRatio q11EdgeS001G037082F00AtanDown q11EdgeS001G037082F00AtanUp q11EdgeS001G037082F00AtanH0 q11EdgeS001G037082F00AtanP6 q11EdgeS001G037082F00AtanSeries
    q11EdgeS001G037082F00AtanDown_exact q11EdgeS001G037082F00AtanUp_exact q11EdgeS001G037082F00AtanH0_exact q11EdgeS001G037082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082F00AtanDown = N3.frac (51534539025) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G037082F00AtanUp = N3.frac (25767269513) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G037082F00AtanH0 = N3.frac (198687831055825987500869388352831552613994949694080141666759228630729176182935150700465429015522263371656404991650802215577) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_84caac77b1e9611a
  have hBridge7 : q11EdgeS001G037082F00AtanP6 = N3.frac (350897882746374029794339447918877573155188791999122027641285112272652515164272026914807691783019026543779177446424961090087890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_94602f8d34e2c0c6
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (51534539025 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51534539025 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G037082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (51534539025 : Int) * (198687831055825987500869388352831552613994949694080141666759228630729176182935150700465429015522263371656404991650802215577 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (10239285783339071306472715715496878117437263496162484872203132013149210044205572062817391737263799412482955081933433065951209369392425 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G037082F00AtanDown * q11EdgeS001G037082F00AtanH0) = N3.frac (10239285783339071306472715715496878117437263496162484872203132013149210044205572062817391737263799412482955081933433065951209369392425) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (51534539025 : Int) * (350897882746374029794339447918877573155188791999122027641285112272652515164272026914807691783019026543779177446424961090087890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (18083360632182886615682899002872351327963369182521361899216936319566517482997581056757007342562165855737898891095187004031240940093994140625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G037082F00AtanDown * q11EdgeS001G037082F00AtanP6) = N3.frac (18083360632182886615682899002872351327963369182521361899216936319566517482997581056757007342562165855737898891095187004031240940093994140625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (18083360632182886615682899002872351327963369182521361899216936319566517482997581056757007342562165855737898891095187004031240940093994140625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (18083360632182886615682899002872351327963369182521361899216936319566517482997581056757007342562165855737898891095187004031240940093994140625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G037082F00AtanDown * q11EdgeS001G037082F00AtanP6) / (13 : Rat)) = N3.frac (18083360632182886615682899002872351327963369182521361899216936319566517482997581056757007342562165855737898891095187004031240940093994140625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((10239285783339071306472715715496878117437263496162484872203132013149210044205572062817391737263799412482955081933433065951209369392425 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (18083360632182886615682899002872351327963369182521361899216936319566517482997581056757007342562165855737898891095187004031240940093994140625 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (160920980452590890965708158412239593128015504140726635294502239124479683130302195518266605943057355932383323716129971058725844289043286502662970346973647690275 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G037082F00AtanDown * q11EdgeS001G037082F00AtanH0) - ((q11EdgeS001G037082F00AtanDown * q11EdgeS001G037082F00AtanP6) / (13 : Rat))) = N3.frac (160920980452590890965708158412239593128015504140726635294502239124479683130302195518266605943057355932383323716129971058725844289043286502662970346973647690275) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((10239285783339071306472715715496878117437263496162484872203132013149210044205572062817391737263799412482955081933433065951209369392425 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (18083360632182886615682899002872351327963369182521361899216936319566517482997581056757007342562165855737898891095187004031240940093994140625 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (160920980452590893750545695768404131943181950583068739800861093232769415609710388731510298324684838672962454470703512842362273517702085123474075121448745346525 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G037082F00AtanDown * q11EdgeS001G037082F00AtanH0) + ((q11EdgeS001G037082F00AtanDown * q11EdgeS001G037082F00AtanP6) / (13 : Rat))) = N3.frac (160920980452590893750545695768404131943181950583068739800861093232769415609710388731510298324684838672962454470703512842362273517702085123474075121448745346525) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((25767269513 : Int) * 1099511627776 - (51534539025 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G037082F00AtanUp - q11EdgeS001G037082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((160920980452590893750545695768404131943181950583068739800861093232769415609710388731510298324684838672962454470703512842362273517702085123474075121448745346525 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (160920980455715764049412003992017110770204910055123086541668729354779431726295385842068883710425265082129009933834499600414801547220428547129042695040341812701 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G037082F00AtanDown * q11EdgeS001G037082F00AtanH0) + ((q11EdgeS001G037082F00AtanDown * q11EdgeS001G037082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G037082F00AtanUp - q11EdgeS001G037082F00AtanDown)) = N3.frac (160920980455715764049412003992017110770204910055123086541668729354779431726295385842068883710425265082129009933834499600414801547220428547129042695040341812701) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G037082F00AtanSeries.lo = N3.frac (160920980452590890965708158412239593128015504140726635294502239124479683130302195518266605943057355932383323716129971058725844289043286502662970346973647690275) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ee8033bce1e9be57
  have hBridge52 : q11EdgeS001G037082F00AtanSeries.hi = N3.frac (160920980455715764049412003992017110770204910055123086541668729354779431726295385842068883710425265082129009933834499600414801547220428547129042695040341812701) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ebd5348056740095
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (160920980452590890965708158412239593128015504140726635294502239124479683130302195518266605943057355932383323716129971058725844289043286502662970346973647690275 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (160920980452590890965708158412239593128015504140726635294502239124479683130302195518266605943057355932383323716129971058725844289043286502662970346973647690275 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G037082F00AtanDown * q11EdgeS001G037082F00AtanH0) - ((q11EdgeS001G037082F00AtanDown * q11EdgeS001G037082F00AtanP6) / (13 : Rat))) = q11EdgeS001G037082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (160920980455715764049412003992017110770204910055123086541668729354779431726295385842068883710425265082129009933834499600414801547220428547129042695040341812701 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (160920980455715764049412003992017110770204910055123086541668729354779431726295385842068883710425265082129009933834499600414801547220428547129042695040341812701 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G037082F00AtanDown * q11EdgeS001G037082F00AtanH0) + ((q11EdgeS001G037082F00AtanDown * q11EdgeS001G037082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G037082F00AtanUp - q11EdgeS001G037082F00AtanDown)) = q11EdgeS001G037082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_20a32b2f9f1a3e53 : q11EdgeS001G037082F00AtanShifted.lo = N3.frac (160920980452590890965708158412239593128015504140726635294502239124479683130302195518266605943057355932383323716129971058725844289043286502662970346973647690275) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G037082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4c819d39e6454b8f : q11EdgeS001G037082F00AtanShifted.hi = N3.frac (160920980455715764049412003992017110770204910055123086541668729354779431726295385842068883710425265082129009933834499600414801547220428547129042695040341812701) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G037082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F00AtanShifted_exact : atanS q11EdgeS001G037082F00AtanReduced = q11EdgeS001G037082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G037082F00AtanReduced q11EdgeS001G037082F00AtanRatio q11EdgeS001G037082F00AtanIndex q11EdgeS001G037082F00AtanSeries q11EdgeS001G037082F00AtanShifted
    q11EdgeS001G037082F00AtanIndex_exact q11EdgeS001G037082F00AtanRatio_exact q11EdgeS001G037082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082F00AtanSeries.lo = N3.frac (160920980452590890965708158412239593128015504140726635294502239124479683130302195518266605943057355932383323716129971058725844289043286502662970346973647690275) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ee8033bce1e9be57
  have hBridge5 : q11EdgeS001G037082F00AtanSeries.hi = N3.frac (160920980455715764049412003992017110770204910055123086541668729354779431726295385842068883710425265082129009933834499600414801547220428547129042695040341812701) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ebd5348056740095
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (160920980452590890965708158412239593128015504140726635294502239124479683130302195518266605943057355932383323716129971058725844289043286502662970346973647690275 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (160920980452590890965708158412239593128015504140726635294502239124479683130302195518266605943057355932383323716129971058725844289043286502662970346973647690275 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G037082F00AtanSeries.lo) = N3.frac (160920980452590890965708158412239593128015504140726635294502239124479683130302195518266605943057355932383323716129971058725844289043286502662970346973647690275) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (160920980455715764049412003992017110770204910055123086541668729354779431726295385842068883710425265082129009933834499600414801547220428547129042695040341812701 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (160920980455715764049412003992017110770204910055123086541668729354779431726295385842068883710425265082129009933834499600414801547220428547129042695040341812701 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G037082F00AtanSeries.hi) = N3.frac (160920980455715764049412003992017110770204910055123086541668729354779431726295385842068883710425265082129009933834499600414801547220428547129042695040341812701) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G037082F00AtanShifted.lo = N3.frac (160920980452590890965708158412239593128015504140726635294502239124479683130302195518266605943057355932383323716129971058725844289043286502662970346973647690275) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_20a32b2f9f1a3e53
  have hBridge17 : q11EdgeS001G037082F00AtanShifted.hi = N3.frac (160920980455715764049412003992017110770204910055123086541668729354779431726295385842068883710425265082129009933834499600414801547220428547129042695040341812701) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c819d39e6454b8f
  have hInt18 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (160920980452590890965708158412239593128015504140726635294502239124479683130302195518266605943057355932383323716129971058725844289043286502662970346973647690275 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (160920980452590890965708158412239593128015504140726635294502239124479683130302195518266605943057355932383323716129971058725844289043286502662970346973647690275 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G037082F00AtanSeries.lo) = q11EdgeS001G037082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (160920980455715764049412003992017110770204910055123086541668729354779431726295385842068883710425265082129009933834499600414801547220428547129042695040341812701 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (160920980455715764049412003992017110770204910055123086541668729354779431726295385842068883710425265082129009933834499600414801547220428547129042695040341812701 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G037082F00AtanSeries.hi) = q11EdgeS001G037082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G037082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_846e8d7e7f86b2d3 : q11EdgeS001G037082F00AtanPositive.lo = N3.frac (499350556695969329211361811616018317623293449551337134741173425438702027263599999402288047229310001513224985224305673347524725656878410195488793111982697497750268368043999923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G037082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ffbdaf346fdbc5af : q11EdgeS001G037082F00AtanPositive.hi = N3.frac (499350556696267340333195899152282200112872804091599131751727095565512899378067890631003381128218668450116769102485206215482760294084900034251455057615249170072252325887638861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G037082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F00AtanPositive_exact : atanP q11EdgeS001G037082F00AtanMagnitude = q11EdgeS001G037082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G037082F00AtanMagnitude q11EdgeS001G037082F00AtanReduced q11EdgeS001G037082F00AtanShifted q11EdgeS001G037082F00AtanPositive
    q11EdgeS001G037082F00AtanReduced_exact q11EdgeS001G037082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082F00AtanMagnitude = N3.frac (75719762326887310487) (3549014806250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3549014806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3549014806249999999 rfl
  have hInt7 : (1 : Int) * 3549014806250000000 < (75719762326887310487 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72170747520637310486 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G037082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G037082F00AtanShifted.lo = N3.frac (160920980452590890965708158412239593128015504140726635294502239124479683130302195518266605943057355932383323716129971058725844289043286502662970346973647690275) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_20a32b2f9f1a3e53
  have hBridge24 : q11EdgeS001G037082F00AtanShifted.hi = N3.frac (160920980455715764049412003992017110770204910055123086541668729354779431726295385842068883710425265082129009933834499600414801547220428547129042695040341812701) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c819d39e6454b8f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (160920980455715764049412003992017110770204910055123086541668729354779431726295385842068883710425265082129009933834499600414801547220428547129042695040341812701 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (499350556695969329211361811616018317623293449551337134741173425438702027263599999402288047229310001513224985224305673347524725656878410195488793111982697497750268368043999923 : Int) * 100000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G037082F00AtanShifted.hi) = N3.frac (499350556695969329211361811616018317623293449551337134741173425438702027263599999402288047229310001513224985224305673347524725656878410195488793111982697497750268368043999923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (160920980452590890965708158412239593128015504140726635294502239124479683130302195518266605943057355932383323716129971058725844289043286502662970346973647690275 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (499350556696267340333195899152282200112872804091599131751727095565512899378067890631003381128218668450116769102485206215482760294084900034251455057615249170072252325887638861 : Int) * 200000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G037082F00AtanShifted.lo) = N3.frac (499350556696267340333195899152282200112872804091599131751727095565512899378067890631003381128218668450116769102485206215482760294084900034251455057615249170072252325887638861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G037082F00AtanPositive.lo = N3.frac (499350556695969329211361811616018317623293449551337134741173425438702027263599999402288047229310001513224985224305673347524725656878410195488793111982697497750268368043999923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_846e8d7e7f86b2d3
  have hBridge46 : q11EdgeS001G037082F00AtanPositive.hi = N3.frac (499350556696267340333195899152282200112872804091599131751727095565512899378067890631003381128218668450116769102485206215482760294084900034251455057615249170072252325887638861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ffbdaf346fdbc5af
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (499350556695969329211361811616018317623293449551337134741173425438702027263599999402288047229310001513224985224305673347524725656878410195488793111982697497750268368043999923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (499350556695969329211361811616018317623293449551337134741173425438702027263599999402288047229310001513224985224305673347524725656878410195488793111982697497750268368043999923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G037082F00AtanShifted.hi) = q11EdgeS001G037082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (499350556696267340333195899152282200112872804091599131751727095565512899378067890631003381128218668450116769102485206215482760294084900034251455057615249170072252325887638861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (499350556696267340333195899152282200112872804091599131751727095565512899378067890631003381128218668450116769102485206215482760294084900034251455057615249170072252325887638861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G037082F00AtanShifted.lo) = q11EdgeS001G037082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G037082F00AtanValue_exact : atanI q11EdgeS001G037082F00AtanArgument = q11EdgeS001G037082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G037082F00AtanArgument q11EdgeS001G037082F00AtanMagnitude q11EdgeS001G037082F00AtanPositive q11EdgeS001G037082F00AtanValue
    q11EdgeS001G037082F00AtanMagnitude_exact q11EdgeS001G037082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082F00AtanArgument = N3.frac (75719762326887310487) (3549014806250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3549014806250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3549014806249999999 rfl
  have hInt7 : (0 : Int) * 3549014806250000000 ≤ (75719762326887310487 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 75719762326887310487 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G037082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G037082F00AtanPositive.lo = N3.frac (499350556695969329211361811616018317623293449551337134741173425438702027263599999402288047229310001513224985224305673347524725656878410195488793111982697497750268368043999923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_846e8d7e7f86b2d3
  have hBridge10 : q11EdgeS001G037082F00AtanPositive.hi = N3.frac (499350556696267340333195899152282200112872804091599131751727095565512899378067890631003381128218668450116769102485206215482760294084900034251455057615249170072252325887638861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ffbdaf346fdbc5af
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1675611975088 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (499350556695969329211361811616018317623293449551337134741173425438702027263599999402288047229310001513224985224305673347524725656878410195488793111982697497750268368043999923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 327552455851011537550820624004686893772974672837670747339540382112491513758631053421132008569410415581722298844832372358455247559838682962213574071744362488901416527748661248 rfl
  have hInt13 : (499350556695969329211361811616018317623293449551337134741173425438702027263599999402288047229310001513224985224305673347524725656878410195488793111982697497750268368043999923 : Int) * 1099511627776 < ((1675611975088 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 113943999392263637499664647755781363911195971240038087737083833931479261476869522683327672412590549081458236336390749567399820404444882424611539952175111098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G037082F00AtanPositive.lo) = N3.frac (1675611975088) 1099511627776 := root129_rdn_cert (1675611975088 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1675611975090 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (499350556696267340333195899152282200112872804091599131751727095565512899378067890631003381128218668450116769102485206215482760294084900034251455057615249170072252325887638861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 327552749663757177963675200947223686722973266615071654053029254438826605709432618997737686063704567308490812979495946463129856228733772690833491667223371967319828135344603135 rfl
  have hInt17 : (499350556696267340333195899152282200112872804091599131751727095565512899378067890631003381128218668450116769102485206215482760294084900034251455057615249170072252325887638861 : Int) * 1099511627776 ≤ (1675611975090 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 113650186646623224645087705218988413912602193839131374248211507596387310675303946077650178118438822312944101672816644892791151509355153804693944473165632680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G037082F00AtanPositive.hi) = N3.frac (1675611975090) 1099511627776 := root129_rup_cert (1675611975090 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G037082F00AtanValue.lo = N3.frac (104725748443) (68719476736) := rfl
  have hBridge20 : q11EdgeS001G037082F00AtanValue.hi = N3.frac (837805987545) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1675611975088 : Int) * 68719476736 = (104725748443 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G037082F00AtanPositive.lo) = q11EdgeS001G037082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1675611975090 : Int) * 549755813888 = (837805987545 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G037082F00AtanPositive.hi) = q11EdgeS001G037082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G037082F00 : EV := ⟨⟨((217156088901 : Rat) / 549755813888), ((217156088903 : Rat) / 549755813888)⟩, ⟨((1170873423421 : Rat) / 1099511627776), ((585436711711 : Rat) / 549755813888)⟩, ⟨((104725748443 : Rat) / 68719476736), ((837805987545 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G037082F00AtU_exact : edge q11EdgeS001G037082F00U q11EdgeS001G037082Y = q11EdgeS001G037082F00 := by
  refine q11Edge082_exact q11EdgeS001G037082F00U q11EdgeS001G037082Y q11EdgeS001G037082F00LogArgument q11EdgeS001G037082F00AtanArgument q11EdgeS001G037082F00LogValue q11EdgeS001G037082F00AtanValue q11EdgeS001G037082F00
    q11EdgeS001G037082F00LogArgument_exact q11EdgeS001G037082F00AtanArgument_exact q11EdgeS001G037082F00LogValue_exact q11EdgeS001G037082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082F00U = N3.frac (227159286980661931461) (78401692340371445000) := rfl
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
  have hInt18 : (0 : Int) * 78401692340371445000 ≤ (227159286980661931461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 227159286980661931461 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G037082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15680338468074289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15680338468074288 rfl
  have hInt22 : (0 : Int) * 15680338468074289 ≤ (2129408883750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2129408883750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G037082F00LogValue.lo = N3.frac (1170873423421) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G037082F00LogValue.hi = N3.frac (585436711711) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1170873423421 : Int) * (1099511627776 : Int) = (1170873423421 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F00LogValue.lo) = N3.frac (1170873423421) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (585436711711 : Int) * (549755813888 : Int) = (585436711711 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F00LogValue.hi) = N3.frac (585436711711) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G037082F00AtanValue.lo = N3.frac (104725748443) (68719476736) := rfl
  have hBridge37 : q11EdgeS001G037082F00AtanValue.hi = N3.frac (837805987545) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1170873423421 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (71361795645 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F00LogValue.lo) - (1 : Rat)) = N3.frac (71361795645) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (17240714473110991706483851264000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (227159286980661931461 : Int) * (71361795645 : Int) * (17240714473110991706483851264000 : Int) = (3242098923275581163950175657469 : Int) * 78401692340371445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G037082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F00LogValue.lo) - (1 : Rat))) = N3.frac (3242098923275581163950175657469) (17240714473110991706483851264000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (67346540910589811353452544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2129408883750000 : Int) * (104725748443 : Int) * (67346540910589811353452544 : Int) = (13937746193243245656328125 : Int) * 15680338468074289 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS001G037082Y * q11EdgeS001G037082F00AtanValue.lo) = N3.frac (13937746193243245656328125) (67346540910589811353452544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (17240714473110991706483851264000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (67346540910589811353452544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (17240714473110991706483851264000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3242098923275581163950175657469 : Int) * 67346540910589811353452544 + (13937746193243245656328125 : Int) * 17240714473110991706483851264000) * (17240714473110991706483851264000 : Int) = (6810161948745852051970175657469 : Int) * 17240714473110991706483851264000 * 67346540910589811353452544 := rfl
  have hBridge57 : ((q11EdgeS001G037082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082F00AtanValue.lo)) = N3.frac (6810161948745852051970175657469) (17240714473110991706483851264000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((585436711711 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (35680897823 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F00LogValue.hi) - (1 : Rat)) = N3.frac (35680897823) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (43101786182777479266209628160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (227159286980661931461 : Int) * (35680897823 : Int) * (43101786182777479266209628160000 : Int) = (8105247308302532553365770109403 : Int) * 78401692340371445000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G037082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F00LogValue.hi) - (1 : Rat))) = N3.frac (8105247308302532553365770109403) (43101786182777479266209628160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (538772327284718490827620352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2129408883750000 : Int) * (837805987545 : Int) * (538772327284718490827620352 : Int) = (111501969546079053305859375 : Int) * 15680338468074289 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G037082Y * q11EdgeS001G037082F00AtanValue.hi) = N3.frac (111501969546079053305859375) (538772327284718490827620352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (43101786182777479266209628160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (538772327284718490827620352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (43101786182777479266209628160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((8105247308302532553365770109403 : Int) * 538772327284718490827620352 + (111501969546079053305859375 : Int) * 43101786182777479266209628160000) * (43101786182777479266209628160000 : Int) = (17025404871988856817834520109403 : Int) * 43101786182777479266209628160000 * 538772327284718490827620352 := rfl
  have hBridge77 : ((q11EdgeS001G037082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082F00AtanValue.hi)) = N3.frac (17025404871988856817834520109403) (43101786182777479266209628160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (17240714473110991706483851264000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (434312177802 : Int) * 17240714473110991706483851264000 ≤ (6810161948745852051970175657469 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4432293282835778536300760530944 rfl
  have hInt80 : (6810161948745852051970175657469 : Int) * 1099511627776 < ((434312177802 : Int)+1) * 17240714473110991706483851264000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12808421190275213170183090733055 rfl
  have hBridge81 : (rdn ((q11EdgeS001G037082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082F00AtanValue.lo))) = N3.frac (434312177802) 1099511627776 := root129_rdn_cert (434312177802 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (43101786182777479266209628160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((434312177806 : Int)-1) * 43101786182777479266209628160000 < (17025404871988856817834520109403 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18364062494891759064643144777727 rfl
  have hInt84 : (17025404871988856817834520109403 : Int) * 1099511627776 ≤ (434312177806 : Int) * 43101786182777479266209628160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24737723687885720201566483382272 rfl
  have hBridge85 : (rup ((q11EdgeS001G037082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082F00AtanValue.hi))) = N3.frac (434312177806) 1099511627776 := root129_rup_cert (434312177806 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G037082F00.g.lo = N3.frac (217156088901) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (434312177802 : Int) * 549755813888 = (217156088901 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G037082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082F00AtanValue.lo))) = q11EdgeS001G037082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G037082F00.g.hi = N3.frac (217156088903) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (434312177806 : Int) * 549755813888 = (217156088903 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G037082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082F00AtanValue.hi))) = q11EdgeS001G037082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G037082F00.l.lo = N3.frac (1170873423421) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1170873423421 : Int) * 1099511627776 = (1170873423421 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F00LogValue.lo) = q11EdgeS001G037082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G037082F00.l.hi = N3.frac (585436711711) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (585436711711 : Int) * 549755813888 = (585436711711 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F00LogValue.hi) = q11EdgeS001G037082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G037082F00.a.lo = N3.frac (104725748443) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (104725748443 : Int) * 68719476736 = (104725748443 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS001G037082F00AtanValue.lo = q11EdgeS001G037082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G037082F00.a.hi = N3.frac (837805987545) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (837805987545 : Int) * 549755813888 = (837805987545 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G037082F00AtanValue.hi = q11EdgeS001G037082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G037082F00_exact : edge (q11EdgeS001G037082X + frequencyEdge 0) q11EdgeS001G037082Y = q11EdgeS001G037082F00 := by
  rw [q11EdgeS001G037082F00U_exact]
  exact q11EdgeS001G037082F00AtU_exact

end Li2Lean.P0.Q11Data
end
