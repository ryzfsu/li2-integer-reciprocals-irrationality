/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G014.Coordinates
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
def q11EdgeS002G014082P07U : Rat := ((12448020366140306987 : Rat) / 9817108303685455625)
def q11EdgeS002G014082P07LogArgument : Rat := ((157589769559837005418013107097101018169 : Rat) / 96375615446289924024520958163844140625)
def q11EdgeS002G014082P07AtanArgument : Rat := ((12448020366140306987 : Rat) / 1623748294531250000)
theorem q11EdgeS002G014082P07U_exact : q11EdgeS002G014082X - pinnedEdge 7 = q11EdgeS002G014082P07U := by
  have hBridge1 : q11EdgeS002G014082X = N3.frac (187938137662291556521) (78536866429483645000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78536866429483645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9817108303685455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187938137662291556521 : Int) * 32 - (36 : Int) * 78536866429483645000) * (9817108303685455625 : Int) = (12448020366140306987 : Int) * 78536866429483645000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G014082X - pinnedEdge 7) = N3.frac (12448020366140306987) (9817108303685455625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G014082P07U = N3.frac (12448020366140306987) (9817108303685455625) := rfl
  have hInt9 : (9817108303685455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9817108303685455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12448020366140306987 : Int) * 9817108303685455625 = (12448020366140306987 : Int) * 9817108303685455625 := rfl
  have hBridge12 : (q11EdgeS002G014082X - pinnedEdge 7) = q11EdgeS002G014082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G014082P07LogArgument_exact : q11EdgeS002G014082P07U ^ 2 + q11EdgeS002G014082Y ^ 2 = q11EdgeS002G014082P07LogArgument := by
  have hBridge1 : q11EdgeS002G014082P07U = N3.frac (12448020366140306987) (9817108303685455625) := rfl
  have hInt2 : (9817108303685455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (9817108303685455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (96375615446289924024520958163844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12448020366140306987 : Int) * (12448020366140306987 : Int) * (96375615446289924024520958163844140625 : Int) = (154953211035843862419355880534601018169 : Int) * 9817108303685455625 * 9817108303685455625 := rfl
  have hBridge6 : (q11EdgeS002G014082P07U * q11EdgeS002G014082P07U) = N3.frac (154953211035843862419355880534601018169) (96375615446289924024520958163844140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P07U ^ 2) = (q11EdgeS002G014082P07U * q11EdgeS002G014082P07U) := pow_two q11EdgeS002G014082P07U
  have hBridge8 : (q11EdgeS002G014082P07U ^ 2) = N3.frac (154953211035843862419355880534601018169) (96375615446289924024520958163844140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082Y = N3.frac (2597997271250000) (15707373285896729) := rfl
  have hInt10 : (15707373285896729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15707373285896729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (246721575542502205502773652899441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2597997271250000 : Int) * (2597997271250000 : Int) * (246721575542502205502773652899441 : Int) = (6749589821422446076562500000000 : Int) * 15707373285896729 * 15707373285896729 := rfl
  have hBridge14 : (q11EdgeS002G014082Y * q11EdgeS002G014082Y) = N3.frac (6749589821422446076562500000000) (246721575542502205502773652899441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G014082Y ^ 2) = (q11EdgeS002G014082Y * q11EdgeS002G014082Y) := pow_two q11EdgeS002G014082Y
  have hBridge16 : (q11EdgeS002G014082Y ^ 2) = N3.frac (6749589821422446076562500000000) (246721575542502205502773652899441) := hBridge15.trans hBridge14
  have hInt17 : (96375615446289924024520958163844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (246721575542502205502773652899441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (96375615446289924024520958163844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((154953211035843862419355880534601018169 : Int) * 246721575542502205502773652899441 + (6749589821422446076562500000000 : Int) * 96375615446289924024520958163844140625) * (96375615446289924024520958163844140625 : Int) = (157589769559837005418013107097101018169 : Int) * 96375615446289924024520958163844140625 * 246721575542502205502773652899441 := rfl
  have hBridge21 : ((q11EdgeS002G014082P07U ^ 2) + (q11EdgeS002G014082Y ^ 2)) = N3.frac (157589769559837005418013107097101018169) (96375615446289924024520958163844140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G014082P07LogArgument = N3.frac (157589769559837005418013107097101018169) (96375615446289924024520958163844140625) := rfl
  have hInt23 : (96375615446289924024520958163844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (96375615446289924024520958163844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (157589769559837005418013107097101018169 : Int) * 96375615446289924024520958163844140625 = (157589769559837005418013107097101018169 : Int) * 96375615446289924024520958163844140625 := rfl
  have hBridge26 : ((q11EdgeS002G014082P07U ^ 2) + (q11EdgeS002G014082Y ^ 2)) = q11EdgeS002G014082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G014082P07AtanArgument_exact : q11EdgeS002G014082P07U / q11EdgeS002G014082Y = q11EdgeS002G014082P07AtanArgument := by
  have hBridge1 : q11EdgeS002G014082P07U = N3.frac (12448020366140306987) (9817108303685455625) := rfl
  have hBridge2 : q11EdgeS002G014082Y = N3.frac (2597997271250000) (15707373285896729) := rfl
  have hInt3 : (9817108303685455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15707373285896729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1623748294531250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2597997271250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12448020366140306987 : Int) * 15707373285896729 * (1623748294531250000 : Int) = (12448020366140306987 : Int) * 9817108303685455625 * (2597997271250000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G014082P07U / q11EdgeS002G014082Y) = N3.frac (12448020366140306987) (1623748294531250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G014082P07AtanArgument = N3.frac (12448020366140306987) (1623748294531250000) := rfl
  have hInt10 : (1623748294531250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1623748294531250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12448020366140306987 : Int) * 1623748294531250000 = (12448020366140306987 : Int) * 1623748294531250000 := rfl
  have hBridge13 : (q11EdgeS002G014082P07U / q11EdgeS002G014082Y) = q11EdgeS002G014082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G014082P07LogK : Int := 1
def q11EdgeS002G014082P07LogDown : Rat := ((449469980677 : Rat) / 549755813888)
def q11EdgeS002G014082P07LogUp : Rat := ((898939961355 : Rat) / 1099511627776)
def q11EdgeS002G014082P07LogY : Rat := ((-100285833211 : Rat) / 999225794565)
theorem q11EdgeS002G014082P07LogK_exact : logRed q11EdgeS002G014082P07LogArgument = q11EdgeS002G014082P07LogK := by
  have hBridge1 : q11EdgeS002G014082P07LogArgument = N3.frac (157589769559837005418013107097101018169) (96375615446289924024520958163844140625) := rfl
  have hInt2 : (96375615446289924024520958163844140625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-41492965204187835791689372924327902571 : Int) * 157589769559837005418013107097101018169 + (67847730928643491192955299682535002772 : Int) * 96375615446289924024520958163844140625 = 1 := rfl
  have hBridge4 : q11EdgeS002G014082P07LogArgument.num = (157589769559837005418013107097101018169 : Int) ∧ q11EdgeS002G014082P07LogArgument.den = (96375615446289924024520958163844140625 : Nat) := N3.canonical hInt2 (-41492965204187835791689372924327902571) (67847730928643491192955299682535002772) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 126 ≤ 157589769559837005418013107097101018169 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (157589769559837005418013107097101018169 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 157589769559837005418013107097101018169 = 126 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 126 ≤ 96375615446289924024520958163844140625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (96375615446289924024520958163844140625 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 96375615446289924024520958163844140625 = 126 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (96375615446289924024520958163844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (96375615446289924024520958163844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (157589769559837005418013107097101018169 : Int) * 1 * (96375615446289924024520958163844140625 : Int) = (157589769559837005418013107097101018169 : Int) * 96375615446289924024520958163844140625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G014082P07LogArgument / pow2z (0 : Int)) = N3.frac (157589769559837005418013107097101018169) (96375615446289924024520958163844140625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (96375615446289924024520958163844140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96375615446289924024520958163844140624 rfl
  have hInt41 : (4 : Int) * 96375615446289924024520958163844140625 < (157589769559837005418013107097101018169 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87266846894351320155955488635926492006 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G014082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (126 : Int) - 126 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G014082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G014082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 157589769559837005418013107097101018169 : Int) - (Nat.log2 96375615446289924024520958163844140625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G014082P07LogArgument (0) he hBridge42
theorem q11EdgeS002G014082P07LogDown_exact : rdn (q11EdgeS002G014082P07LogArgument / pow2z q11EdgeS002G014082P07LogK) = q11EdgeS002G014082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G014082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G014082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G014082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P07LogArgument = N3.frac (157589769559837005418013107097101018169) (96375615446289924024520958163844140625) := rfl
  have hInt10 : (96375615446289924024520958163844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (192751230892579848049041916327688281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (157589769559837005418013107097101018169 : Int) * 1 * (192751230892579848049041916327688281250 : Int) = (157589769559837005418013107097101018169 : Int) * 96375615446289924024520958163844140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P07LogArgument / pow2z q11EdgeS002G014082P07LogK) = N3.frac (157589769559837005418013107097101018169) (192751230892579848049041916327688281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (192751230892579848049041916327688281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (898939961354 : Int) * 192751230892579848049041916327688281250 ≤ (157589769559837005418013107097101018169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69461329835990135698753430670458249644 rfl
  have hInt18 : (157589769559837005418013107097101018169 : Int) * 1099511627776 < ((898939961354 : Int)+1) * 192751230892579848049041916327688281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123289901056589712350288485657230031605 rfl
  have hBridge19 : (rdn (q11EdgeS002G014082P07LogArgument / pow2z q11EdgeS002G014082P07LogK)) = N3.frac (898939961354) 1099511627776 := root129_rdn_cert (898939961354 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G014082P07LogDown = N3.frac (449469980677) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (898939961354 : Int) * 549755813888 = (449469980677 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G014082P07LogArgument / pow2z q11EdgeS002G014082P07LogK)) = q11EdgeS002G014082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G014082P07LogUp_exact : rup (q11EdgeS002G014082P07LogArgument / pow2z q11EdgeS002G014082P07LogK) = q11EdgeS002G014082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G014082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G014082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G014082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P07LogArgument = N3.frac (157589769559837005418013107097101018169) (96375615446289924024520958163844140625) := rfl
  have hInt10 : (96375615446289924024520958163844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (192751230892579848049041916327688281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (157589769559837005418013107097101018169 : Int) * 1 * (192751230892579848049041916327688281250 : Int) = (157589769559837005418013107097101018169 : Int) * 96375615446289924024520958163844140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P07LogArgument / pow2z q11EdgeS002G014082P07LogK) = N3.frac (157589769559837005418013107097101018169) (192751230892579848049041916327688281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (192751230892579848049041916327688281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((898939961355 : Int)-1) * 192751230892579848049041916327688281250 < (157589769559837005418013107097101018169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69461329835990135698753430670458249643 rfl
  have hInt18 : (157589769559837005418013107097101018169 : Int) * 1099511627776 ≤ (898939961355 : Int) * 192751230892579848049041916327688281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123289901056589712350288485657230031606 rfl
  have hBridge19 : (rup (q11EdgeS002G014082P07LogArgument / pow2z q11EdgeS002G014082P07LogK)) = N3.frac (898939961355) 1099511627776 := root129_rup_cert (898939961355 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G014082P07LogUp = N3.frac (898939961355) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (898939961355 : Int) * 1099511627776 = (898939961355 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G014082P07LogArgument / pow2z q11EdgeS002G014082P07LogK)) = q11EdgeS002G014082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G014082P07LogY_exact : logCoordinate q11EdgeS002G014082P07LogDown = q11EdgeS002G014082P07LogY := by
  have hBridge1 : q11EdgeS002G014082P07LogDown = N3.frac (449469980677) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((449469980677 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-100285833211 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G014082P07LogDown - (1 : Rat)) = N3.frac (-100285833211) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((449469980677 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (999225794565 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G014082P07LogDown + (1 : Rat)) = N3.frac (999225794565) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (999225794565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (999225794565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-100285833211 : Int) * 549755813888 * (999225794565 : Int) = (-100285833211 : Int) * 549755813888 * (999225794565 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G014082P07LogDown - (1 : Rat)) / (q11EdgeS002G014082P07LogDown + (1 : Rat))) = N3.frac (-100285833211) (999225794565) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G014082P07LogDown = ((q11EdgeS002G014082P07LogDown - (1 : Rat)) / (q11EdgeS002G014082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G014082P07LogDown = N3.frac (-100285833211) (999225794565) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G014082P07LogY = N3.frac (-100285833211) (999225794565) := rfl
  have hInt23 : (999225794565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (999225794565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-100285833211 : Int) * 999225794565 = (-100285833211 : Int) * 999225794565 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G014082P07LogDown = q11EdgeS002G014082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G014082P07LogH0 : Rat := ((76664037701851969522177194975941228367378638745784441131630454174384521100505353439586876773622892641039477765392536819132 : Rat) / 76405934433396439003360066702635852262634684440476157668627271242508951022706243170590736344718646598093066203040751953125)
def q11EdgeS002G014082P07LogH1 : Rat := ((25663408087131310849129511424658597171885472552890516554704708884019730311484232804996991996909167 : Rat) / 76524379746557689470755635056075891315408072611507783884736510884199764250157610097279104030078125)
def q11EdgeS002G014082P07LogH2 : Rat := ((15439760424749001708713669143502129853930196859480710247649131755498358752 : Rat) / 76643008674935662352827998090912371804976629820120911144159201791745203125)
def q11EdgeS002G014082P07LogH3 : Rat := ((11052594703120462826059773347888894879330113346887 : Rat) / 76761821503172669887973659308617297723837747248125)
def q11EdgeS002G014082P07LogH4 : Rat := ((1230387700983336890451796 : Rat) / 10982974073764611418931475)
def q11EdgeS002G014082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G014082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G014082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G014082P07LogP1 : Rat := ((10057248342824510570521 : Rat) / 998452188524055583539225)
def q11EdgeS002G014082P07LogP2 : Rat := ((101148244229246364101347420333264864914211441 : Rat) / 996906772768476232311346224787237632777113600625)
def q11EdgeS002G014082P07LogP3 : Rat := ((1017273011654196859824458028691772005109118796959701292939735530761 : Rat) / 995363749025138472114649325856004828636060127534037807067002620672015625)
def q11EdgeS002G014082P07LogP4 : Rat := ((10230967310659270397025754654966822980571972472994966135374219945952039940000606855296481 : Rat) / 993823113591658304815008247481505082018286657292308881619954686807789146105942988276352000390625)
def q11EdgeS002G014082P07LogP5 : Rat := ((102895379030619686821710328814653173638462235087736473661949907894807955905561137009858046423031227239913636601 : Rat) / 992284862771382324718961905229037042371879018707482567125029496655960402892288872345334238243099306468741119520009765625)
def q11EdgeS002G014082P07LogP6 : Rat := ((1034844380239999740188716231984988184300430615127143649110874804051625033587285363549453699316033346630322638414377754198658377239121 : Rat) / 990748992873378848696970564388970202535427305015697162245036717540268601529397262618195241216076957187758281785330282466386765563480000244140625)
theorem q11EdgeS002G014082P07LogH6_exact : hsum (q11EdgeS002G014082P07LogY ^ 2) 6 0 = q11EdgeS002G014082P07LogH6 := by
  have hBridge1 : q11EdgeS002G014082P07LogY = N3.frac (-100285833211) (999225794565) := rfl
  have hInt2 : (999225794565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (999225794565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (998452188524055583539225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100285833211 : Int) * (-100285833211 : Int) * (998452188524055583539225 : Int) = (10057248342824510570521 : Int) * 999225794565 * 999225794565 := rfl
  have hBridge6 : (q11EdgeS002G014082P07LogY * q11EdgeS002G014082P07LogY) = N3.frac (10057248342824510570521) (998452188524055583539225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P07LogY ^ 2) = (q11EdgeS002G014082P07LogY * q11EdgeS002G014082P07LogY) := pow_two q11EdgeS002G014082P07LogY
  have hBridge8 : (q11EdgeS002G014082P07LogY ^ 2) = N3.frac (10057248342824510570521) (998452188524055583539225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G014082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G014082P07LogH5_exact : hsum (q11EdgeS002G014082P07LogY ^ 2) 5 1 = q11EdgeS002G014082P07LogH5 := by
  have hBridge1 : q11EdgeS002G014082P07LogY = N3.frac (-100285833211) (999225794565) := rfl
  have hInt2 : (999225794565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (999225794565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (998452188524055583539225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100285833211 : Int) * (-100285833211 : Int) * (998452188524055583539225 : Int) = (10057248342824510570521 : Int) * 999225794565 * 999225794565 := rfl
  have hBridge6 : (q11EdgeS002G014082P07LogY * q11EdgeS002G014082P07LogY) = N3.frac (10057248342824510570521) (998452188524055583539225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P07LogY ^ 2) = (q11EdgeS002G014082P07LogY * q11EdgeS002G014082P07LogY) := pow_two q11EdgeS002G014082P07LogY
  have hBridge8 : (q11EdgeS002G014082P07LogY ^ 2) = N3.frac (10057248342824510570521) (998452188524055583539225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (998452188524055583539225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10057248342824510570521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 998452188524055583539225 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G014082P07LogY ^ 2) * q11EdgeS002G014082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G014082P07LogY ^ 2) * q11EdgeS002G014082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G014082P07LogY ^ 2) * q11EdgeS002G014082P07LogH6)) = q11EdgeS002G014082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082P07LogY ^ 2) 5 0 q11EdgeS002G014082P07LogH6 q11EdgeS002G014082P07LogH5 q11EdgeS002G014082P07LogH6_exact hBridge32
theorem q11EdgeS002G014082P07LogH4_exact : hsum (q11EdgeS002G014082P07LogY ^ 2) 4 2 = q11EdgeS002G014082P07LogH4 := by
  have hBridge1 : q11EdgeS002G014082P07LogY = N3.frac (-100285833211) (999225794565) := rfl
  have hInt2 : (999225794565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (999225794565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (998452188524055583539225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100285833211 : Int) * (-100285833211 : Int) * (998452188524055583539225 : Int) = (10057248342824510570521 : Int) * 999225794565 * 999225794565 := rfl
  have hBridge6 : (q11EdgeS002G014082P07LogY * q11EdgeS002G014082P07LogY) = N3.frac (10057248342824510570521) (998452188524055583539225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P07LogY ^ 2) = (q11EdgeS002G014082P07LogY * q11EdgeS002G014082P07LogY) := pow_two q11EdgeS002G014082P07LogY
  have hBridge8 : (q11EdgeS002G014082P07LogY ^ 2) = N3.frac (10057248342824510570521) (998452188524055583539225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P07LogH4 = N3.frac (1230387700983336890451796) (10982974073764611418931475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (998452188524055583539225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10982974073764611418931475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10057248342824510570521 : Int) * (1 : Int) * (10982974073764611418931475 : Int) = (10057248342824510570521 : Int) * 998452188524055583539225 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G014082P07LogY ^ 2) * q11EdgeS002G014082P07LogH5) = N3.frac (10057248342824510570521) (10982974073764611418931475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10982974073764611418931475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10982974073764611418931475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10982974073764611418931475 + (10057248342824510570521 : Int) * 9) * (10982974073764611418931475 : Int) = (1230387700983336890451796 : Int) * 9 * 10982974073764611418931475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G014082P07LogY ^ 2) * q11EdgeS002G014082P07LogH5)) = N3.frac (1230387700983336890451796) (10982974073764611418931475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10982974073764611418931475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10982974073764611418931475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1230387700983336890451796 : Int) * 10982974073764611418931475 = (1230387700983336890451796 : Int) * 10982974073764611418931475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G014082P07LogY ^ 2) * q11EdgeS002G014082P07LogH5)) = q11EdgeS002G014082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082P07LogY ^ 2) 4 1 q11EdgeS002G014082P07LogH5 q11EdgeS002G014082P07LogH4 q11EdgeS002G014082P07LogH5_exact hBridge32
theorem q11EdgeS002G014082P07LogH3_exact : hsum (q11EdgeS002G014082P07LogY ^ 2) 3 3 = q11EdgeS002G014082P07LogH3 := by
  have hBridge1 : q11EdgeS002G014082P07LogY = N3.frac (-100285833211) (999225794565) := rfl
  have hInt2 : (999225794565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (999225794565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (998452188524055583539225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100285833211 : Int) * (-100285833211 : Int) * (998452188524055583539225 : Int) = (10057248342824510570521 : Int) * 999225794565 * 999225794565 := rfl
  have hBridge6 : (q11EdgeS002G014082P07LogY * q11EdgeS002G014082P07LogY) = N3.frac (10057248342824510570521) (998452188524055583539225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P07LogY ^ 2) = (q11EdgeS002G014082P07LogY * q11EdgeS002G014082P07LogY) := pow_two q11EdgeS002G014082P07LogY
  have hBridge8 : (q11EdgeS002G014082P07LogY ^ 2) = N3.frac (10057248342824510570521) (998452188524055583539225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P07LogH3 = N3.frac (11052594703120462826059773347888894879330113346887) (76761821503172669887973659308617297723837747248125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082P07LogH4 = N3.frac (1230387700983336890451796) (10982974073764611418931475) := rfl
  have hInt19 : (998452188524055583539225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10982974073764611418931475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10965974500453238555424808472659613960548249606875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10057248342824510570521 : Int) * (1230387700983336890451796 : Int) * (10965974500453238555424808472659613960548249606875 : Int) = (12374314666746324376423553604182988397409105716 : Int) * 998452188524055583539225 * 10982974073764611418931475 := rfl
  have hBridge23 : ((q11EdgeS002G014082P07LogY ^ 2) * q11EdgeS002G014082P07LogH4) = N3.frac (12374314666746324376423553604182988397409105716) (10965974500453238555424808472659613960548249606875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10965974500453238555424808472659613960548249606875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (76761821503172669887973659308617297723837747248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10965974500453238555424808472659613960548249606875 + (12374314666746324376423553604182988397409105716 : Int) * 7) * (76761821503172669887973659308617297723837747248125 : Int) = (11052594703120462826059773347888894879330113346887 : Int) * 7 * 10965974500453238555424808472659613960548249606875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G014082P07LogY ^ 2) * q11EdgeS002G014082P07LogH4)) = N3.frac (11052594703120462826059773347888894879330113346887) (76761821503172669887973659308617297723837747248125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (76761821503172669887973659308617297723837747248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (76761821503172669887973659308617297723837747248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11052594703120462826059773347888894879330113346887 : Int) * 76761821503172669887973659308617297723837747248125 = (11052594703120462826059773347888894879330113346887 : Int) * 76761821503172669887973659308617297723837747248125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G014082P07LogY ^ 2) * q11EdgeS002G014082P07LogH4)) = q11EdgeS002G014082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082P07LogY ^ 2) 3 2 q11EdgeS002G014082P07LogH4 q11EdgeS002G014082P07LogH3 q11EdgeS002G014082P07LogH4_exact hBridge32
theorem q11EdgeS002G014082P07LogH2_exact : hsum (q11EdgeS002G014082P07LogY ^ 2) 2 4 = q11EdgeS002G014082P07LogH2 := by
  have hBridge1 : q11EdgeS002G014082P07LogY = N3.frac (-100285833211) (999225794565) := rfl
  have hInt2 : (999225794565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (999225794565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (998452188524055583539225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100285833211 : Int) * (-100285833211 : Int) * (998452188524055583539225 : Int) = (10057248342824510570521 : Int) * 999225794565 * 999225794565 := rfl
  have hBridge6 : (q11EdgeS002G014082P07LogY * q11EdgeS002G014082P07LogY) = N3.frac (10057248342824510570521) (998452188524055583539225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P07LogY ^ 2) = (q11EdgeS002G014082P07LogY * q11EdgeS002G014082P07LogY) := pow_two q11EdgeS002G014082P07LogY
  have hBridge8 : (q11EdgeS002G014082P07LogY ^ 2) = N3.frac (10057248342824510570521) (998452188524055583539225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P07LogH2 = N3.frac (15439760424749001708713669143502129853930196859480710247649131755498358752) (76643008674935662352827998090912371804976629820120911144159201791745203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082P07LogH3 = N3.frac (11052594703120462826059773347888894879330113346887) (76761821503172669887973659308617297723837747248125) := rfl
  have hInt19 : (998452188524055583539225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (76761821503172669887973659308617297723837747248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (76643008674935662352827998090912371804976629820120911144159201791745203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10057248342824510570521 : Int) * (11052594703120462826059773347888894879330113346887 : Int) * (76643008674935662352827998090912371804976629820120911144159201791745203125 : Int) = (111158689761869238148069525319655492934870895456528018817291397149318127 : Int) * 998452188524055583539225 * 76761821503172669887973659308617297723837747248125 := rfl
  have hBridge23 : ((q11EdgeS002G014082P07LogY ^ 2) * q11EdgeS002G014082P07LogH3) = N3.frac (111158689761869238148069525319655492934870895456528018817291397149318127) (76643008674935662352827998090912371804976629820120911144159201791745203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (76643008674935662352827998090912371804976629820120911144159201791745203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (76643008674935662352827998090912371804976629820120911144159201791745203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 76643008674935662352827998090912371804976629820120911144159201791745203125 + (111158689761869238148069525319655492934870895456528018817291397149318127 : Int) * 5) * (76643008674935662352827998090912371804976629820120911144159201791745203125 : Int) = (15439760424749001708713669143502129853930196859480710247649131755498358752 : Int) * 5 * 76643008674935662352827998090912371804976629820120911144159201791745203125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G014082P07LogY ^ 2) * q11EdgeS002G014082P07LogH3)) = N3.frac (15439760424749001708713669143502129853930196859480710247649131755498358752) (76643008674935662352827998090912371804976629820120911144159201791745203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (76643008674935662352827998090912371804976629820120911144159201791745203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (76643008674935662352827998090912371804976629820120911144159201791745203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15439760424749001708713669143502129853930196859480710247649131755498358752 : Int) * 76643008674935662352827998090912371804976629820120911144159201791745203125 = (15439760424749001708713669143502129853930196859480710247649131755498358752 : Int) * 76643008674935662352827998090912371804976629820120911144159201791745203125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G014082P07LogY ^ 2) * q11EdgeS002G014082P07LogH3)) = q11EdgeS002G014082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082P07LogY ^ 2) 2 3 q11EdgeS002G014082P07LogH3 q11EdgeS002G014082P07LogH2 q11EdgeS002G014082P07LogH3_exact hBridge32
theorem q11EdgeS002G014082P07LogH1_exact : hsum (q11EdgeS002G014082P07LogY ^ 2) 1 5 = q11EdgeS002G014082P07LogH1 := by
  have hBridge1 : q11EdgeS002G014082P07LogY = N3.frac (-100285833211) (999225794565) := rfl
  have hInt2 : (999225794565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (999225794565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (998452188524055583539225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100285833211 : Int) * (-100285833211 : Int) * (998452188524055583539225 : Int) = (10057248342824510570521 : Int) * 999225794565 * 999225794565 := rfl
  have hBridge6 : (q11EdgeS002G014082P07LogY * q11EdgeS002G014082P07LogY) = N3.frac (10057248342824510570521) (998452188524055583539225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P07LogY ^ 2) = (q11EdgeS002G014082P07LogY * q11EdgeS002G014082P07LogY) := pow_two q11EdgeS002G014082P07LogY
  have hBridge8 : (q11EdgeS002G014082P07LogY ^ 2) = N3.frac (10057248342824510570521) (998452188524055583539225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P07LogH1 = N3.frac (25663408087131310849129511424658597171885472552890516554704708884019730311484232804996991996909167) (76524379746557689470755635056075891315408072611507783884736510884199764250157610097279104030078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082P07LogH2 = N3.frac (15439760424749001708713669143502129853930196859480710247649131755498358752) (76643008674935662352827998090912371804976629820120911144159201791745203125) := rfl
  have hInt19 : (998452188524055583539225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (76643008674935662352827998090912371804976629820120911144159201791745203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (76524379746557689470755635056075891315408072611507783884736510884199764250157610097279104030078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10057248342824510570521 : Int) * (15439760424749001708713669143502129853930196859480710247649131755498358752 : Int) * (76524379746557689470755635056075891315408072611507783884736510884199764250157610097279104030078125 : Int) = (155281504945414358877633072633300066749448349054588593125871922619808894765029439237290653549792 : Int) * 998452188524055583539225 * 76643008674935662352827998090912371804976629820120911144159201791745203125 := rfl
  have hBridge23 : ((q11EdgeS002G014082P07LogY ^ 2) * q11EdgeS002G014082P07LogH2) = N3.frac (155281504945414358877633072633300066749448349054588593125871922619808894765029439237290653549792) (76524379746557689470755635056075891315408072611507783884736510884199764250157610097279104030078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (76524379746557689470755635056075891315408072611507783884736510884199764250157610097279104030078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (76524379746557689470755635056075891315408072611507783884736510884199764250157610097279104030078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 76524379746557689470755635056075891315408072611507783884736510884199764250157610097279104030078125 + (155281504945414358877633072633300066749448349054588593125871922619808894765029439237290653549792 : Int) * 3) * (76524379746557689470755635056075891315408072611507783884736510884199764250157610097279104030078125 : Int) = (25663408087131310849129511424658597171885472552890516554704708884019730311484232804996991996909167 : Int) * 3 * 76524379746557689470755635056075891315408072611507783884736510884199764250157610097279104030078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G014082P07LogY ^ 2) * q11EdgeS002G014082P07LogH2)) = N3.frac (25663408087131310849129511424658597171885472552890516554704708884019730311484232804996991996909167) (76524379746557689470755635056075891315408072611507783884736510884199764250157610097279104030078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (76524379746557689470755635056075891315408072611507783884736510884199764250157610097279104030078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (76524379746557689470755635056075891315408072611507783884736510884199764250157610097279104030078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25663408087131310849129511424658597171885472552890516554704708884019730311484232804996991996909167 : Int) * 76524379746557689470755635056075891315408072611507783884736510884199764250157610097279104030078125 = (25663408087131310849129511424658597171885472552890516554704708884019730311484232804996991996909167 : Int) * 76524379746557689470755635056075891315408072611507783884736510884199764250157610097279104030078125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G014082P07LogY ^ 2) * q11EdgeS002G014082P07LogH2)) = q11EdgeS002G014082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082P07LogY ^ 2) 1 4 q11EdgeS002G014082P07LogH2 q11EdgeS002G014082P07LogH1 q11EdgeS002G014082P07LogH2_exact hBridge32
theorem q11EdgeS002G014082P07LogH0_exact : hsum (q11EdgeS002G014082P07LogY ^ 2) 0 6 = q11EdgeS002G014082P07LogH0 := by
  have hBridge1 : q11EdgeS002G014082P07LogY = N3.frac (-100285833211) (999225794565) := rfl
  have hInt2 : (999225794565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (999225794565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (998452188524055583539225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100285833211 : Int) * (-100285833211 : Int) * (998452188524055583539225 : Int) = (10057248342824510570521 : Int) * 999225794565 * 999225794565 := rfl
  have hBridge6 : (q11EdgeS002G014082P07LogY * q11EdgeS002G014082P07LogY) = N3.frac (10057248342824510570521) (998452188524055583539225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P07LogY ^ 2) = (q11EdgeS002G014082P07LogY * q11EdgeS002G014082P07LogY) := pow_two q11EdgeS002G014082P07LogY
  have hBridge8 : (q11EdgeS002G014082P07LogY ^ 2) = N3.frac (10057248342824510570521) (998452188524055583539225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G014082P07LogH0 = N3.frac (76664037701851969522177194975941228367378638745784441131630454174384521100505353439586876773622892641039477765392536819132) (76405934433396439003360066702635852262634684440476157668627271242508951022706243170590736344718646598093066203040751953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G014082P07LogH1 = N3.frac (25663408087131310849129511424658597171885472552890516554704708884019730311484232804996991996909167) (76524379746557689470755635056075891315408072611507783884736510884199764250157610097279104030078125) := rfl
  have hInt19 : (998452188524055583539225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (76524379746557689470755635056075891315408072611507783884736510884199764250157610097279104030078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (76405934433396439003360066702635852262634684440476157668627271242508951022706243170590736344718646598093066203040751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10057248342824510570521 : Int) * (25663408087131310849129511424658597171885472552890516554704708884019730311484232804996991996909167 : Int) * (76405934433396439003360066702635852262634684440476157668627271242508951022706243170590736344718646598093066203040751953125 : Int) = (258103268455530518817128273305376104743954305308283463003182931875570077799110268996140428904246042946411562351784866007 : Int) * 998452188524055583539225 * 76524379746557689470755635056075891315408072611507783884736510884199764250157610097279104030078125 := rfl
  have hBridge23 : ((q11EdgeS002G014082P07LogY ^ 2) * q11EdgeS002G014082P07LogH1) = N3.frac (258103268455530518817128273305376104743954305308283463003182931875570077799110268996140428904246042946411562351784866007) (76405934433396439003360066702635852262634684440476157668627271242508951022706243170590736344718646598093066203040751953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (76405934433396439003360066702635852262634684440476157668627271242508951022706243170590736344718646598093066203040751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (76405934433396439003360066702635852262634684440476157668627271242508951022706243170590736344718646598093066203040751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 76405934433396439003360066702635852262634684440476157668627271242508951022706243170590736344718646598093066203040751953125 + (258103268455530518817128273305376104743954305308283463003182931875570077799110268996140428904246042946411562351784866007 : Int) * 1) * (76405934433396439003360066702635852262634684440476157668627271242508951022706243170590736344718646598093066203040751953125 : Int) = (76664037701851969522177194975941228367378638745784441131630454174384521100505353439586876773622892641039477765392536819132 : Int) * 1 * 76405934433396439003360066702635852262634684440476157668627271242508951022706243170590736344718646598093066203040751953125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G014082P07LogY ^ 2) * q11EdgeS002G014082P07LogH1)) = N3.frac (76664037701851969522177194975941228367378638745784441131630454174384521100505353439586876773622892641039477765392536819132) (76405934433396439003360066702635852262634684440476157668627271242508951022706243170590736344718646598093066203040751953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (76405934433396439003360066702635852262634684440476157668627271242508951022706243170590736344718646598093066203040751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (76405934433396439003360066702635852262634684440476157668627271242508951022706243170590736344718646598093066203040751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (76664037701851969522177194975941228367378638745784441131630454174384521100505353439586876773622892641039477765392536819132 : Int) * 76405934433396439003360066702635852262634684440476157668627271242508951022706243170590736344718646598093066203040751953125 = (76664037701851969522177194975941228367378638745784441131630454174384521100505353439586876773622892641039477765392536819132 : Int) * 76405934433396439003360066702635852262634684440476157668627271242508951022706243170590736344718646598093066203040751953125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G014082P07LogY ^ 2) * q11EdgeS002G014082P07LogH1)) = q11EdgeS002G014082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G014082P07LogY ^ 2) 0 5 q11EdgeS002G014082P07LogH1 q11EdgeS002G014082P07LogH0 q11EdgeS002G014082P07LogH1_exact hBridge32
theorem q11EdgeS002G014082P07LogP0_exact : (q11EdgeS002G014082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G014082P07LogP0 := by
  have hBridge1 : q11EdgeS002G014082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G014082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G014082P07LogP1_exact : (q11EdgeS002G014082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G014082P07LogP1 := by
  have hBridge1 : q11EdgeS002G014082P07LogP1 = N3.frac (10057248342824510570521) (998452188524055583539225) := rfl
  have hBridge2 : q11EdgeS002G014082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G014082P07LogY = N3.frac (-100285833211) (999225794565) := rfl
  have hInt4 : (999225794565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (999225794565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (998452188524055583539225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100285833211 : Int) * (-100285833211 : Int) * (998452188524055583539225 : Int) = (10057248342824510570521 : Int) * 999225794565 * 999225794565 := rfl
  have hBridge8 : (q11EdgeS002G014082P07LogY * q11EdgeS002G014082P07LogY) = N3.frac (10057248342824510570521) (998452188524055583539225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P07LogY ^ 2) = (q11EdgeS002G014082P07LogY * q11EdgeS002G014082P07LogY) := pow_two q11EdgeS002G014082P07LogY
  have hBridge10 : (q11EdgeS002G014082P07LogY ^ 2) = N3.frac (10057248342824510570521) (998452188524055583539225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (998452188524055583539225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (998452188524055583539225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10057248342824510570521 : Int) * (998452188524055583539225 : Int) = (10057248342824510570521 : Int) * 1 * 998452188524055583539225 := rfl
  have hBridge15 : (q11EdgeS002G014082P07LogP0 * (q11EdgeS002G014082P07LogY ^ 2)) = N3.frac (10057248342824510570521) (998452188524055583539225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (998452188524055583539225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (998452188524055583539225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10057248342824510570521 : Int) * 998452188524055583539225 = (10057248342824510570521 : Int) * 998452188524055583539225 := rfl
  have hBridge19 : (q11EdgeS002G014082P07LogP0 * (q11EdgeS002G014082P07LogY ^ 2)) = q11EdgeS002G014082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P07LogY ^ 2) 0 q11EdgeS002G014082P07LogP0 q11EdgeS002G014082P07LogP1 q11EdgeS002G014082P07LogP0_exact hBridge19
theorem q11EdgeS002G014082P07LogP2_exact : (q11EdgeS002G014082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G014082P07LogP2 := by
  have hBridge1 : q11EdgeS002G014082P07LogP2 = N3.frac (101148244229246364101347420333264864914211441) (996906772768476232311346224787237632777113600625) := rfl
  have hBridge2 : q11EdgeS002G014082P07LogP1 = N3.frac (10057248342824510570521) (998452188524055583539225) := rfl
  have hBridge3 : q11EdgeS002G014082P07LogY = N3.frac (-100285833211) (999225794565) := rfl
  have hInt4 : (999225794565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (999225794565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (998452188524055583539225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100285833211 : Int) * (-100285833211 : Int) * (998452188524055583539225 : Int) = (10057248342824510570521 : Int) * 999225794565 * 999225794565 := rfl
  have hBridge8 : (q11EdgeS002G014082P07LogY * q11EdgeS002G014082P07LogY) = N3.frac (10057248342824510570521) (998452188524055583539225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P07LogY ^ 2) = (q11EdgeS002G014082P07LogY * q11EdgeS002G014082P07LogY) := pow_two q11EdgeS002G014082P07LogY
  have hBridge10 : (q11EdgeS002G014082P07LogY ^ 2) = N3.frac (10057248342824510570521) (998452188524055583539225) := hBridge9.trans hBridge8
  have hInt11 : (998452188524055583539225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (998452188524055583539225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (996906772768476232311346224787237632777113600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10057248342824510570521 : Int) * (10057248342824510570521 : Int) * (996906772768476232311346224787237632777113600625 : Int) = (101148244229246364101347420333264864914211441 : Int) * 998452188524055583539225 * 998452188524055583539225 := rfl
  have hBridge15 : (q11EdgeS002G014082P07LogP1 * (q11EdgeS002G014082P07LogY ^ 2)) = N3.frac (101148244229246364101347420333264864914211441) (996906772768476232311346224787237632777113600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (996906772768476232311346224787237632777113600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (996906772768476232311346224787237632777113600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (101148244229246364101347420333264864914211441 : Int) * 996906772768476232311346224787237632777113600625 = (101148244229246364101347420333264864914211441 : Int) * 996906772768476232311346224787237632777113600625 := rfl
  have hBridge19 : (q11EdgeS002G014082P07LogP1 * (q11EdgeS002G014082P07LogY ^ 2)) = q11EdgeS002G014082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P07LogY ^ 2) 1 q11EdgeS002G014082P07LogP1 q11EdgeS002G014082P07LogP2 q11EdgeS002G014082P07LogP1_exact hBridge19
theorem q11EdgeS002G014082P07LogP3_exact : (q11EdgeS002G014082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G014082P07LogP3 := by
  have hBridge1 : q11EdgeS002G014082P07LogP3 = N3.frac (1017273011654196859824458028691772005109118796959701292939735530761) (995363749025138472114649325856004828636060127534037807067002620672015625) := rfl
  have hBridge2 : q11EdgeS002G014082P07LogP2 = N3.frac (101148244229246364101347420333264864914211441) (996906772768476232311346224787237632777113600625) := rfl
  have hBridge3 : q11EdgeS002G014082P07LogY = N3.frac (-100285833211) (999225794565) := rfl
  have hInt4 : (999225794565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (999225794565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (998452188524055583539225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100285833211 : Int) * (-100285833211 : Int) * (998452188524055583539225 : Int) = (10057248342824510570521 : Int) * 999225794565 * 999225794565 := rfl
  have hBridge8 : (q11EdgeS002G014082P07LogY * q11EdgeS002G014082P07LogY) = N3.frac (10057248342824510570521) (998452188524055583539225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P07LogY ^ 2) = (q11EdgeS002G014082P07LogY * q11EdgeS002G014082P07LogY) := pow_two q11EdgeS002G014082P07LogY
  have hBridge10 : (q11EdgeS002G014082P07LogY ^ 2) = N3.frac (10057248342824510570521) (998452188524055583539225) := hBridge9.trans hBridge8
  have hInt11 : (996906772768476232311346224787237632777113600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (998452188524055583539225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (995363749025138472114649325856004828636060127534037807067002620672015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (101148244229246364101347420333264864914211441 : Int) * (10057248342824510570521 : Int) * (995363749025138472114649325856004828636060127534037807067002620672015625 : Int) = (1017273011654196859824458028691772005109118796959701292939735530761 : Int) * 996906772768476232311346224787237632777113600625 * 998452188524055583539225 := rfl
  have hBridge15 : (q11EdgeS002G014082P07LogP2 * (q11EdgeS002G014082P07LogY ^ 2)) = N3.frac (1017273011654196859824458028691772005109118796959701292939735530761) (995363749025138472114649325856004828636060127534037807067002620672015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (995363749025138472114649325856004828636060127534037807067002620672015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (995363749025138472114649325856004828636060127534037807067002620672015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1017273011654196859824458028691772005109118796959701292939735530761 : Int) * 995363749025138472114649325856004828636060127534037807067002620672015625 = (1017273011654196859824458028691772005109118796959701292939735530761 : Int) * 995363749025138472114649325856004828636060127534037807067002620672015625 := rfl
  have hBridge19 : (q11EdgeS002G014082P07LogP2 * (q11EdgeS002G014082P07LogY ^ 2)) = q11EdgeS002G014082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P07LogY ^ 2) 2 q11EdgeS002G014082P07LogP2 q11EdgeS002G014082P07LogP3 q11EdgeS002G014082P07LogP2_exact hBridge19
theorem q11EdgeS002G014082P07LogP4_exact : (q11EdgeS002G014082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G014082P07LogP4 := by
  have hBridge1 : q11EdgeS002G014082P07LogP4 = N3.frac (10230967310659270397025754654966822980571972472994966135374219945952039940000606855296481) (993823113591658304815008247481505082018286657292308881619954686807789146105942988276352000390625) := rfl
  have hBridge2 : q11EdgeS002G014082P07LogP3 = N3.frac (1017273011654196859824458028691772005109118796959701292939735530761) (995363749025138472114649325856004828636060127534037807067002620672015625) := rfl
  have hBridge3 : q11EdgeS002G014082P07LogY = N3.frac (-100285833211) (999225794565) := rfl
  have hInt4 : (999225794565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (999225794565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (998452188524055583539225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100285833211 : Int) * (-100285833211 : Int) * (998452188524055583539225 : Int) = (10057248342824510570521 : Int) * 999225794565 * 999225794565 := rfl
  have hBridge8 : (q11EdgeS002G014082P07LogY * q11EdgeS002G014082P07LogY) = N3.frac (10057248342824510570521) (998452188524055583539225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P07LogY ^ 2) = (q11EdgeS002G014082P07LogY * q11EdgeS002G014082P07LogY) := pow_two q11EdgeS002G014082P07LogY
  have hBridge10 : (q11EdgeS002G014082P07LogY ^ 2) = N3.frac (10057248342824510570521) (998452188524055583539225) := hBridge9.trans hBridge8
  have hInt11 : (995363749025138472114649325856004828636060127534037807067002620672015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (998452188524055583539225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (993823113591658304815008247481505082018286657292308881619954686807789146105942988276352000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1017273011654196859824458028691772005109118796959701292939735530761 : Int) * (10057248342824510570521 : Int) * (993823113591658304815008247481505082018286657292308881619954686807789146105942988276352000390625 : Int) = (10230967310659270397025754654966822980571972472994966135374219945952039940000606855296481 : Int) * 995363749025138472114649325856004828636060127534037807067002620672015625 * 998452188524055583539225 := rfl
  have hBridge15 : (q11EdgeS002G014082P07LogP3 * (q11EdgeS002G014082P07LogY ^ 2)) = N3.frac (10230967310659270397025754654966822980571972472994966135374219945952039940000606855296481) (993823113591658304815008247481505082018286657292308881619954686807789146105942988276352000390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (993823113591658304815008247481505082018286657292308881619954686807789146105942988276352000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (993823113591658304815008247481505082018286657292308881619954686807789146105942988276352000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10230967310659270397025754654966822980571972472994966135374219945952039940000606855296481 : Int) * 993823113591658304815008247481505082018286657292308881619954686807789146105942988276352000390625 = (10230967310659270397025754654966822980571972472994966135374219945952039940000606855296481 : Int) * 993823113591658304815008247481505082018286657292308881619954686807789146105942988276352000390625 := rfl
  have hBridge19 : (q11EdgeS002G014082P07LogP3 * (q11EdgeS002G014082P07LogY ^ 2)) = q11EdgeS002G014082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P07LogY ^ 2) 3 q11EdgeS002G014082P07LogP3 q11EdgeS002G014082P07LogP4 q11EdgeS002G014082P07LogP3_exact hBridge19
theorem q11EdgeS002G014082P07LogP5_exact : (q11EdgeS002G014082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G014082P07LogP5 := by
  have hBridge1 : q11EdgeS002G014082P07LogP5 = N3.frac (102895379030619686821710328814653173638462235087736473661949907894807955905561137009858046423031227239913636601) (992284862771382324718961905229037042371879018707482567125029496655960402892288872345334238243099306468741119520009765625) := rfl
  have hBridge2 : q11EdgeS002G014082P07LogP4 = N3.frac (10230967310659270397025754654966822980571972472994966135374219945952039940000606855296481) (993823113591658304815008247481505082018286657292308881619954686807789146105942988276352000390625) := rfl
  have hBridge3 : q11EdgeS002G014082P07LogY = N3.frac (-100285833211) (999225794565) := rfl
  have hInt4 : (999225794565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (999225794565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (998452188524055583539225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100285833211 : Int) * (-100285833211 : Int) * (998452188524055583539225 : Int) = (10057248342824510570521 : Int) * 999225794565 * 999225794565 := rfl
  have hBridge8 : (q11EdgeS002G014082P07LogY * q11EdgeS002G014082P07LogY) = N3.frac (10057248342824510570521) (998452188524055583539225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P07LogY ^ 2) = (q11EdgeS002G014082P07LogY * q11EdgeS002G014082P07LogY) := pow_two q11EdgeS002G014082P07LogY
  have hBridge10 : (q11EdgeS002G014082P07LogY ^ 2) = N3.frac (10057248342824510570521) (998452188524055583539225) := hBridge9.trans hBridge8
  have hInt11 : (993823113591658304815008247481505082018286657292308881619954686807789146105942988276352000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (998452188524055583539225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (992284862771382324718961905229037042371879018707482567125029496655960402892288872345334238243099306468741119520009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10230967310659270397025754654966822980571972472994966135374219945952039940000606855296481 : Int) * (10057248342824510570521 : Int) * (992284862771382324718961905229037042371879018707482567125029496655960402892288872345334238243099306468741119520009765625 : Int) = (102895379030619686821710328814653173638462235087736473661949907894807955905561137009858046423031227239913636601 : Int) * 993823113591658304815008247481505082018286657292308881619954686807789146105942988276352000390625 * 998452188524055583539225 := rfl
  have hBridge15 : (q11EdgeS002G014082P07LogP4 * (q11EdgeS002G014082P07LogY ^ 2)) = N3.frac (102895379030619686821710328814653173638462235087736473661949907894807955905561137009858046423031227239913636601) (992284862771382324718961905229037042371879018707482567125029496655960402892288872345334238243099306468741119520009765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (992284862771382324718961905229037042371879018707482567125029496655960402892288872345334238243099306468741119520009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (992284862771382324718961905229037042371879018707482567125029496655960402892288872345334238243099306468741119520009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (102895379030619686821710328814653173638462235087736473661949907894807955905561137009858046423031227239913636601 : Int) * 992284862771382324718961905229037042371879018707482567125029496655960402892288872345334238243099306468741119520009765625 = (102895379030619686821710328814653173638462235087736473661949907894807955905561137009858046423031227239913636601 : Int) * 992284862771382324718961905229037042371879018707482567125029496655960402892288872345334238243099306468741119520009765625 := rfl
  have hBridge19 : (q11EdgeS002G014082P07LogP4 * (q11EdgeS002G014082P07LogY ^ 2)) = q11EdgeS002G014082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P07LogY ^ 2) 4 q11EdgeS002G014082P07LogP4 q11EdgeS002G014082P07LogP5 q11EdgeS002G014082P07LogP4_exact hBridge19
theorem q11EdgeS002G014082P07LogP6_exact : (q11EdgeS002G014082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G014082P07LogP6 := by
  have hBridge1 : q11EdgeS002G014082P07LogP6 = N3.frac (1034844380239999740188716231984988184300430615127143649110874804051625033587285363549453699316033346630322638414377754198658377239121) (990748992873378848696970564388970202535427305015697162245036717540268601529397262618195241216076957187758281785330282466386765563480000244140625) := rfl
  have hBridge2 : q11EdgeS002G014082P07LogP5 = N3.frac (102895379030619686821710328814653173638462235087736473661949907894807955905561137009858046423031227239913636601) (992284862771382324718961905229037042371879018707482567125029496655960402892288872345334238243099306468741119520009765625) := rfl
  have hBridge3 : q11EdgeS002G014082P07LogY = N3.frac (-100285833211) (999225794565) := rfl
  have hInt4 : (999225794565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (999225794565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (998452188524055583539225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100285833211 : Int) * (-100285833211 : Int) * (998452188524055583539225 : Int) = (10057248342824510570521 : Int) * 999225794565 * 999225794565 := rfl
  have hBridge8 : (q11EdgeS002G014082P07LogY * q11EdgeS002G014082P07LogY) = N3.frac (10057248342824510570521) (998452188524055583539225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P07LogY ^ 2) = (q11EdgeS002G014082P07LogY * q11EdgeS002G014082P07LogY) := pow_two q11EdgeS002G014082P07LogY
  have hBridge10 : (q11EdgeS002G014082P07LogY ^ 2) = N3.frac (10057248342824510570521) (998452188524055583539225) := hBridge9.trans hBridge8
  have hInt11 : (992284862771382324718961905229037042371879018707482567125029496655960402892288872345334238243099306468741119520009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (998452188524055583539225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (990748992873378848696970564388970202535427305015697162245036717540268601529397262618195241216076957187758281785330282466386765563480000244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (102895379030619686821710328814653173638462235087736473661949907894807955905561137009858046423031227239913636601 : Int) * (10057248342824510570521 : Int) * (990748992873378848696970564388970202535427305015697162245036717540268601529397262618195241216076957187758281785330282466386765563480000244140625 : Int) = (1034844380239999740188716231984988184300430615127143649110874804051625033587285363549453699316033346630322638414377754198658377239121 : Int) * 992284862771382324718961905229037042371879018707482567125029496655960402892288872345334238243099306468741119520009765625 * 998452188524055583539225 := rfl
  have hBridge15 : (q11EdgeS002G014082P07LogP5 * (q11EdgeS002G014082P07LogY ^ 2)) = N3.frac (1034844380239999740188716231984988184300430615127143649110874804051625033587285363549453699316033346630322638414377754198658377239121) (990748992873378848696970564388970202535427305015697162245036717540268601529397262618195241216076957187758281785330282466386765563480000244140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (990748992873378848696970564388970202535427305015697162245036717540268601529397262618195241216076957187758281785330282466386765563480000244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (990748992873378848696970564388970202535427305015697162245036717540268601529397262618195241216076957187758281785330282466386765563480000244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1034844380239999740188716231984988184300430615127143649110874804051625033587285363549453699316033346630322638414377754198658377239121 : Int) * 990748992873378848696970564388970202535427305015697162245036717540268601529397262618195241216076957187758281785330282466386765563480000244140625 = (1034844380239999740188716231984988184300430615127143649110874804051625033587285363549453699316033346630322638414377754198658377239121 : Int) * 990748992873378848696970564388970202535427305015697162245036717540268601529397262618195241216076957187758281785330282466386765563480000244140625 := rfl
  have hBridge19 : (q11EdgeS002G014082P07LogP5 * (q11EdgeS002G014082P07LogY ^ 2)) = q11EdgeS002G014082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P07LogY ^ 2) 5 q11EdgeS002G014082P07LogP5 q11EdgeS002G014082P07LogP6 q11EdgeS002G014082P07LogP5_exact hBridge19
def q11EdgeS002G014082P07LogPositive : QI := ⟨((540676094737 : Rat) / 1099511627776), ((135169023685 : Rat) / 274877906944)⟩
theorem q11EdgeS002G014082P07LogPositive_exact : logPos q11EdgeS002G014082P07LogArgument q11EdgeS002G014082P07LogK = q11EdgeS002G014082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G014082P07LogArgument q11EdgeS002G014082P07LogK q11EdgeS002G014082P07LogDown q11EdgeS002G014082P07LogUp q11EdgeS002G014082P07LogY q11EdgeS002G014082P07LogH0 q11EdgeS002G014082P07LogP6 q11EdgeS002G014082P07LogPositive
    q11EdgeS002G014082P07LogDown_exact q11EdgeS002G014082P07LogUp_exact q11EdgeS002G014082P07LogY_exact q11EdgeS002G014082P07LogH0_exact q11EdgeS002G014082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082P07LogDown = N3.frac (449469980677) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G014082P07LogUp = N3.frac (898939961355) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G014082P07LogY = N3.frac (-100285833211) (999225794565) := rfl
  have hBridge7 : q11EdgeS002G014082P07LogH0 = N3.frac (76664037701851969522177194975941228367378638745784441131630454174384521100505353439586876773622892641039477765392536819132) (76405934433396439003360066702635852262634684440476157668627271242508951022706243170590736344718646598093066203040751953125) := rfl
  have hBridge8 : q11EdgeS002G014082P07LogP6 = N3.frac (1034844380239999740188716231984988184300430615127143649110874804051625033587285363549453699316033346630322638414377754198658377239121) (990748992873378848696970564388970202535427305015697162245036717540268601529397262618195241216076957187758281785330282466386765563480000244140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (449469980677 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 449469980676 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G014082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (999225794565 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 999225794564 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-100285833211 : Int) * 1 < (0 : Int) * 999225794565 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100285833210 rfl
  have hBridge16 : q11EdgeS002G014082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G014082P07LogY) = N3.frac (100285833211) (999225794565) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-100285833211) (999225794565))
  have hInt18 : (999225794565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (76405934433396439003360066702635852262634684440476157668627271242508951022706243170590736344718646598093066203040751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (76346780543691849834774019355732709056987095620362831093372303080123781389788315188719633364479913388350978290550542989436403759765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-100285833211 : Int) * (76664037701851969522177194975941228367378638745784441131630454174384521100505353439586876773622892641039477765392536819132 : Int) * (76346780543691849834774019355732709056987095620362831093372303080123781389788315188719633364479913388350978290550542989436403759765625 : Int) = (-7688316898249742361312917540945069185789395998543960692685539823820504791665390042855014688863955215610644360846698935387648225792852 : Int) * 999225794565 * 76405934433396439003360066702635852262634684440476157668627271242508951022706243170590736344718646598093066203040751953125 := rfl
  have hBridge22 : (q11EdgeS002G014082P07LogY * q11EdgeS002G014082P07LogH0) = N3.frac (-7688316898249742361312917540945069185789395998543960692685539823820504791665390042855014688863955215610644360846698935387648225792852) (76346780543691849834774019355732709056987095620362831093372303080123781389788315188719633364479913388350978290550542989436403759765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (76346780543691849834774019355732709056987095620362831093372303080123781389788315188719633364479913388350978290550542989436403759765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (76346780543691849834774019355732709056987095620362831093372303080123781389788315188719633364479913388350978290550542989436403759765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7688316898249742361312917540945069185789395998543960692685539823820504791665390042855014688863955215610644360846698935387648225792852 : Int) * (76346780543691849834774019355732709056987095620362831093372303080123781389788315188719633364479913388350978290550542989436403759765625 : Int) = (-15376633796499484722625835081890138371578791997087921385371079647641009583330780085710029377727910431221288721693397870775296451585704 : Int) * 1 * 76346780543691849834774019355732709056987095620362831093372303080123781389788315188719633364479913388350978290550542989436403759765625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G014082P07LogY * q11EdgeS002G014082P07LogH0)) = N3.frac (-15376633796499484722625835081890138371578791997087921385371079647641009583330780085710029377727910431221288721693397870775296451585704) (76346780543691849834774019355732709056987095620362831093372303080123781389788315188719633364479913388350978290550542989436403759765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (999225794565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (990748992873378848696970564388970202535427305015697162245036717540268601529397262618195241216076957187758281785330282466386765563480000244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (989981949618375502525495327109985244350571326416106606741712533311774365746733353945202112130436334398125257008105818258431203724768683190437810001220703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (100285833211 : Int) * (1034844380239999740188716231984988184300430615127143649110874804051625033587285363549453699316033346630322638414377754198658377239121 : Int) * (989981949618375502525495327109985244350571326416106606741712533311774365746733353945202112130436334398125257008105818258431203724768683190437810001220703125 : Int) = (103780230916089278095248929705054908506558713384118861553571099045423575151846772979182012639774664978282684991141748961915408979770407270247531 : Int) * 999225794565 * 990748992873378848696970564388970202535427305015697162245036717540268601529397262618195241216076957187758281785330282466386765563480000244140625 := rfl
  have hBridge32 : ((-q11EdgeS002G014082P07LogY) * q11EdgeS002G014082P07LogP6) = N3.frac (103780230916089278095248929705054908506558713384118861553571099045423575151846772979182012639774664978282684991141748961915408979770407270247531) (989981949618375502525495327109985244350571326416106606741712533311774365746733353945202112130436334398125257008105818258431203724768683190437810001220703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (999225794565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (999225794565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (998452188524055583539225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-100285833211 : Int) * (-100285833211 : Int) * (998452188524055583539225 : Int) = (10057248342824510570521 : Int) * 999225794565 * 999225794565 := rfl
  have hBridge37 : (q11EdgeS002G014082P07LogY * q11EdgeS002G014082P07LogY) = N3.frac (10057248342824510570521) (998452188524055583539225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G014082P07LogY ^ 2) = (q11EdgeS002G014082P07LogY * q11EdgeS002G014082P07LogY) := pow_two q11EdgeS002G014082P07LogY
  have hBridge39 : (q11EdgeS002G014082P07LogY ^ 2) = N3.frac (10057248342824510570521) (998452188524055583539225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (998452188524055583539225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (998452188524055583539225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 998452188524055583539225 - (10057248342824510570521 : Int) * 1) * (998452188524055583539225 : Int) = (988394940181231072968704 : Int) * 1 * 998452188524055583539225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G014082P07LogY ^ 2)) = N3.frac (988394940181231072968704) (998452188524055583539225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (989981949618375502525495327109985244350571326416106606741712533311774365746733353945202112130436334398125257008105818258431203724768683190437810001220703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (998452188524055583539225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (980010020630024444825583444904985165355212166367537166760368055641240397573075281565569408288911216407136195207443592620854069845148528067320217600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (988394940181231072968704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (103780230916089278095248929705054908506558713384118861553571099045423575151846772979182012639774664978282684991141748961915408979770407270247531 : Int) * 998452188524055583539225 * (980010020630024444825583444904985165355212166367537166760368055641240397573075281565569408288911216407136195207443592620854069845148528067320217600000000000 : Int) = (103780230916089278095248929705054908506558713384118861553571099045423575151846772979182012639774664978282684991141748961915408979770407270247531 : Int) * 989981949618375502525495327109985244350571326416106606741712533311774365746733353945202112130436334398125257008105818258431203724768683190437810001220703125 * (988394940181231072968704 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G014082P07LogY) * q11EdgeS002G014082P07LogP6) / ((1 : Rat) - (q11EdgeS002G014082P07LogY ^ 2))) = N3.frac (103780230916089278095248929705054908506558713384118861553571099045423575151846772979182012639774664978282684991141748961915408979770407270247531) (980010020630024444825583444904985165355212166367537166760368055641240397573075281565569408288911216407136195207443592620854069845148528067320217600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (980010020630024444825583444904985165355212166367537166760368055641240397573075281565569408288911216407136195207443592620854069845148528067320217600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (490005010315012222412791722452492582677606083183768583380184027820620198786537640782784704144455608203568097603721796310427034922574264033660108800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (103780230916089278095248929705054908506558713384118861553571099045423575151846772979182012639774664978282684991141748961915408979770407270247531 : Int) * (490005010315012222412791722452492582677606083183768583380184027820620198786537640782784704144455608203568097603721796310427034922574264033660108800000000000 : Int) = (103780230916089278095248929705054908506558713384118861553571099045423575151846772979182012639774664978282684991141748961915408979770407270247531 : Int) * 1 * 980010020630024444825583444904985165355212166367537166760368055641240397573075281565569408288911216407136195207443592620854069845148528067320217600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G014082P07LogY) * q11EdgeS002G014082P07LogP6) / ((1 : Rat) - (q11EdgeS002G014082P07LogY ^ 2)))) = N3.frac (103780230916089278095248929705054908506558713384118861553571099045423575151846772979182012639774664978282684991141748961915408979770407270247531) (490005010315012222412791722452492582677606083183768583380184027820620198786537640782784704144455608203568097603721796310427034922574264033660108800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G014082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G014082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G014082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G014082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((898939961355 : Int) * 549755813888 - (449469980677 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G014082P07LogUp - q11EdgeS002G014082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (898939961354 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (449469980677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (898939961354 : Int) = (1 : Int) * 1099511627776 * (449469980677 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G014082P07LogUp - q11EdgeS002G014082P07LogDown) / q11EdgeS002G014082P07LogDown) = N3.frac (1) (898939961354) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (76346780543691849834774019355732709056987095620362831093372303080123781389788315188719633364479913388350978290550542989436403759765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (490005010315012222412791722452492582677606083183768583380184027820620198786537640782784704144455608203568097603721796310427034922574264033660108800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (7546077158851188225156992525768385773235133681030036184054834028437551061312679668054884443824616366334948703097315663180576337807643666118365675520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-15376633796499484722625835081890138371578791997087921385371079647641009583330780085710029377727910431221288721693397870775296451585704 : Int) * 490005010315012222412791722452492582677606083183768583380184027820620198786537640782784704144455608203568097603721796310427034922574264033660108800000000000 - (103780230916089278095248929705054908506558713384118861553571099045423575151846772979182012639774664978282684991141748961915408979770407270247531 : Int) * 76346780543691849834774019355732709056987095620362831093372303080123781389788315188719633364479913388350978290550542989436403759765625) * (7546077158851188225156992525768385773235133681030036184054834028437551061312679668054884443824616366334948703097315663180576337807643666118365675520000000000 : Int) = (-1519818704149578640959819478597470633307559078762106968147884644441419043794251539047969090017674989436363552130023239098950414038980552097083065235118392739 : Int) * 76346780543691849834774019355732709056987095620362831093372303080123781389788315188719633364479913388350978290550542989436403759765625 * 490005010315012222412791722452492582677606083183768583380184027820620198786537640782784704144455608203568097603721796310427034922574264033660108800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G014082P07LogY * q11EdgeS002G014082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G014082P07LogY) * q11EdgeS002G014082P07LogP6) / ((1 : Rat) - (q11EdgeS002G014082P07LogY ^ 2))))) = N3.frac (-1519818704149578640959819478597470633307559078762106968147884644441419043794251539047969090017674989436363552130023239098950414038980552097083065235118392739) (7546077158851188225156992525768385773235133681030036184054834028437551061312679668054884443824616366334948703097315663180576337807643666118365675520000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G014082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (7546077158851188225156992525768385773235133681030036184054834028437551061312679668054884443824616366334948703097315663180576337807643666118365675520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (368460798772030675056493775672284461583746761769044735549552442794802297915658186916742404483623846012448667143423616366239078994513850884685824000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1519818704149578640959819478597470633307559078762106968147884644441419043794251539047969090017674989436363552130023239098950414038980552097083065235118392739 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 7546077158851188225156992525768385773235133681030036184054834028437551061312679668054884443824616366334948703097315663180576337807643666118365675520000000000) * (368460798772030675056493775672284461583746761769044735549552442794802297915658186916742404483623846012448667143423616366239078994513850884685824000000000000000000000 : Int) = (181187666152144776687228505806328249111573653644416495812861636820771449326595926620902114373028485346977922021254074815485605008246260221475263526010407636054620233 : Int) * 7546077158851188225156992525768385773235133681030036184054834028437551061312679668054884443824616366334948703097315663180576337807643666118365675520000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G014082P07LogY * q11EdgeS002G014082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G014082P07LogY) * q11EdgeS002G014082P07LogP6) / ((1 : Rat) - (q11EdgeS002G014082P07LogY ^ 2))))) + ((q11EdgeS002G014082P07LogK : Rat) * L2.lo)) = N3.frac (181187666152144776687228505806328249111573653644416495812861636820771449326595926620902114373028485346977922021254074815485605008246260221475263526010407636054620233) (368460798772030675056493775672284461583746761769044735549552442794802297915658186916742404483623846012448667143423616366239078994513850884685824000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (76346780543691849834774019355732709056987095620362831093372303080123781389788315188719633364479913388350978290550542989436403759765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (490005010315012222412791722452492582677606083183768583380184027820620198786537640782784704144455608203568097603721796310427034922574264033660108800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (12576795264751980375261654209613976288725222801716726973424723380729251768854466113424807406374360610558247838495526105300960563012739443530609459200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-15376633796499484722625835081890138371578791997087921385371079647641009583330780085710029377727910431221288721693397870775296451585704 : Int) * 490005010315012222412791722452492582677606083183768583380184027820620198786537640782784704144455608203568097603721796310427034922574264033660108800000000000 + (103780230916089278095248929705054908506558713384118861553571099045423575151846772979182012639774664978282684991141748961915408979770407270247531 : Int) * 76346780543691849834774019355732709056987095620362831093372303080123781389788315188719633364479913388350978290550542989436403759765625) * (12576795264751980375261654209613976288725222801716726973424723380729251768854466113424807406374360610558247838495526105300960563012739443530609459200000000000 : Int) = (-2533031173577303683079339881386894943787738979300174932959422972509281756572754154888820349016526972411764154081153554002038746951589262500843561151991281307 : Int) * 76346780543691849834774019355732709056987095620362831093372303080123781389788315188719633364479913388350978290550542989436403759765625 * 490005010315012222412791722452492582677606083183768583380184027820620198786537640782784704144455608203568097603721796310427034922574264033660108800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G014082P07LogY * q11EdgeS002G014082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G014082P07LogY) * q11EdgeS002G014082P07LogP6) / ((1 : Rat) - (q11EdgeS002G014082P07LogY ^ 2))))) = N3.frac (-2533031173577303683079339881386894943787738979300174932959422972509281756572754154888820349016526972411764154081153554002038746951589262500843561151991281307) (12576795264751980375261654209613976288725222801716726973424723380729251768854466113424807406374360610558247838495526105300960563012739443530609459200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (12576795264751980375261654209613976288725222801716726973424723380729251768854466113424807406374360610558247838495526105300960563012739443530609459200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (898939961354 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (12576795264751980375261654209613976288725222801716726973424723380729251768854466113424807406374360610558247838495526105300960563012739443530609459200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2533031173577303683079339881386894943787738979300174932959422972509281756572754154888820349016526972411764154081153554002038746951589262500843561151991281307 : Int) * 898939961354 + (1 : Int) * 12576795264751980375261654209613976288725222801716726973424723380729251768854466113424807406374360610558247838495526105300960563012739443530609459200000000000) * (12576795264751980375261654209613976288725222801716726973424723380729251768854466113424807406374360610558247838495526105300960563012739443530609459200000000000 : Int) = (-2533031173563312987587497936036832120675916345678105916384127689684748168771950668650911261353658027626119282569606674039264536051336614922388316351991281307 : Int) * 12576795264751980375261654209613976288725222801716726973424723380729251768854466113424807406374360610558247838495526105300960563012739443530609459200000000000 * 898939961354 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G014082P07LogY * q11EdgeS002G014082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G014082P07LogY) * q11EdgeS002G014082P07LogP6) / ((1 : Rat) - (q11EdgeS002G014082P07LogY ^ 2))))) + ((q11EdgeS002G014082P07LogUp - q11EdgeS002G014082P07LogDown) / q11EdgeS002G014082P07LogDown)) = N3.frac (-2533031173563312987587497936036832120675916345678105916384127689684748168771950668650911261353658027626119282569606674039264536051336614922388316351991281307) (12576795264751980375261654209613976288725222801716726973424723380729251768854466113424807406374360610558247838495526105300960563012739443530609459200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G014082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (12576795264751980375261654209613976288725222801716726973424723380729251768854466113424807406374360610558247838495526105300960563012739443530609459200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (122820266257343558352164591890761487194582253923014911849850814264934099305219395638914134827874615337482889047807872122079692998171283628228608000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2533031173563312987587497936036832120675916345678105916384127689684748168771950668650911261353658027626119282569606674039264536051336614922388316351991281307 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 12576795264751980375261654209613976288725222801716726973424723380729251768854466113424807406374360610558247838495526105300960563012739443530609459200000000000) * (122820266257343558352164591890761487194582253923014911849850814264934099305219395638914134827874615337482889047807872122079692998171283628228608000000000000000000000 : Int) = (60395888717570245360828557829554444839391189624327175103158357526057933934306975082713788844830993366452713379351681368210804552085926239300847148021230729285758269 : Int) * 12576795264751980375261654209613976288725222801716726973424723380729251768854466113424807406374360610558247838495526105300960563012739443530609459200000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G014082P07LogY * q11EdgeS002G014082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G014082P07LogY) * q11EdgeS002G014082P07LogP6) / ((1 : Rat) - (q11EdgeS002G014082P07LogY ^ 2))))) + ((q11EdgeS002G014082P07LogUp - q11EdgeS002G014082P07LogDown) / q11EdgeS002G014082P07LogDown)) + ((q11EdgeS002G014082P07LogK : Rat) * L2.hi)) = N3.frac (60395888717570245360828557829554444839391189624327175103158357526057933934306975082713788844830993366452713379351681368210804552085926239300847148021230729285758269) (122820266257343558352164591890761487194582253923014911849850814264934099305219395638914134827874615337482889047807872122079692998171283628228608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (368460798772030675056493775672284461583746761769044735549552442794802297915658186916742404483623846012448667143423616366239078994513850884685824000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (540676094737 : Int) * 368460798772030675056493775672284461583746761769044735549552442794802297915658186916742404483623846012448667143423616366239078994513850884685824000000000000000000000 ≤ (181187666152144776687228505806328249111573653644416495812861636820771449326595926620902114373028485346977922021254074815485605008246260221475263526010407636054620233 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 142011356275739766745341165971472533831014852924458258997853538120482822852864821835695462972463966135977500291640451683625934991661432097356327035715678831334391808 rfl
  have hInt115 : (181187666152144776687228505806328249111573653644416495812861636820771449326595926620902114373028485346977922021254074815485605008246260221475263526010407636054620233 : Int) * 1099511627776 < ((540676094737 : Int)+1) * 368460798772030675056493775672284461583746761769044735549552442794802297915658186916742404483623846012448667143423616366239078994513850884685824000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 226449442496290908311152609700811927752731908844586476551698904674319475062793365081046941511159879876471166851783164682613144002852418787329496964284321168665608191 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G014082P07LogY * q11EdgeS002G014082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G014082P07LogY) * q11EdgeS002G014082P07LogP6) / ((1 : Rat) - (q11EdgeS002G014082P07LogY ^ 2))))) + ((q11EdgeS002G014082P07LogK : Rat) * L2.lo))) = N3.frac (540676094737) 1099511627776 := root129_rdn_cert (540676094737 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (122820266257343558352164591890761487194582253923014911849850814264934099305219395638914134827874615337482889047807872122079692998171283628228608000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((540676094740 : Int)-1) * 122820266257343558352164591890761487194582253923014911849850814264934099305219395638914134827874615337482889047807872122079692998171283628228608000000000000000000000 < (60395888717570245360828557829554444839391189624327175103158357526057933934306975082713788844830993366452713379351681368210804552085926239300847148021230729285758269 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9122898222002476389328216904519739068889334625753805650737555048893990019448015018321219741399982058946400976395468587295434868974038138497304563855668202642079743 rfl
  have hInt119 : (60395888717570245360828557829554444839391189624327175103158357526057933934306975082713788844830993366452713379351681368210804552085926239300847148021230729285758269 : Int) * 1099511627776 ≤ (540676094740 : Int) * 122820266257343558352164591890761487194582253923014911849850814264934099305219395638914134827874615337482889047807872122079692998171283628228608000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 113697368035341081962836374986241748125692919297261106199113259216040109285771380620592915086474633278536488071412403534784258129197245489731303436144331797357920256 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G014082P07LogY * q11EdgeS002G014082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G014082P07LogY) * q11EdgeS002G014082P07LogP6) / ((1 : Rat) - (q11EdgeS002G014082P07LogY ^ 2))))) + ((q11EdgeS002G014082P07LogUp - q11EdgeS002G014082P07LogDown) / q11EdgeS002G014082P07LogDown)) + ((q11EdgeS002G014082P07LogK : Rat) * L2.hi))) = N3.frac (540676094740) 1099511627776 := root129_rup_cert (540676094740 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G014082P07LogPositive.lo = N3.frac (540676094737) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G014082P07LogPositive.hi = N3.frac (135169023685) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (540676094737 : Int) * 1099511627776 = (540676094737 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G014082P07LogY * q11EdgeS002G014082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G014082P07LogY) * q11EdgeS002G014082P07LogP6) / ((1 : Rat) - (q11EdgeS002G014082P07LogY ^ 2))))) + ((q11EdgeS002G014082P07LogK : Rat) * L2.lo))) = q11EdgeS002G014082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (540676094740 : Int) * 274877906944 = (135169023685 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G014082P07LogY * q11EdgeS002G014082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G014082P07LogY) * q11EdgeS002G014082P07LogP6) / ((1 : Rat) - (q11EdgeS002G014082P07LogY ^ 2))))) + ((q11EdgeS002G014082P07LogUp - q11EdgeS002G014082P07LogDown) / q11EdgeS002G014082P07LogDown)) + ((q11EdgeS002G014082P07LogK : Rat) * L2.hi))) = q11EdgeS002G014082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G014082P07LogValue : QI := ⟨((540676094737 : Rat) / 1099511627776), ((135169023685 : Rat) / 274877906944)⟩
theorem q11EdgeS002G014082P07LogValue_exact : logI q11EdgeS002G014082P07LogArgument = q11EdgeS002G014082P07LogValue := by
  refine q11LogI082_exact q11EdgeS002G014082P07LogArgument q11EdgeS002G014082P07LogK q11EdgeS002G014082P07LogPositive q11EdgeS002G014082P07LogValue q11EdgeS002G014082P07LogK_exact q11EdgeS002G014082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082P07LogArgument = N3.frac (157589769559837005418013107097101018169) (96375615446289924024520958163844140625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (96375615446289924024520958163844140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96375615446289924024520958163844140624 rfl
  have hInt7 : (0 : Int) * 96375615446289924024520958163844140625 < (157589769559837005418013107097101018169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157589769559837005418013107097101018168 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G014082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G014082P07LogPositive.lo = N3.frac (540676094737) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G014082P07LogPositive.hi = N3.frac (135169023685) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G014082P07LogValue.lo = N3.frac (540676094737) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G014082P07LogValue.hi = N3.frac (135169023685) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (540676094737 : Int) * 1099511627776 = (540676094737 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G014082P07LogPositive.lo = q11EdgeS002G014082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (135169023685 : Int) * 274877906944 = (135169023685 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G014082P07LogPositive.hi = q11EdgeS002G014082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G014082P07AtanMagnitude : Rat := ((12448020366140306987 : Rat) / 1623748294531250000)
def q11EdgeS002G014082P07AtanReduced : Rat := ((1623748294531250000 : Rat) / 12448020366140306987)
def q11EdgeS002G014082P07AtanRatio : Rat := ((-5953027188015306987 : Rat) / 51415829759092477948)
def q11EdgeS002G014082P07AtanDown : Rat := ((-127303646453 : Rat) / 1099511627776)
def q11EdgeS002G014082P07AtanUp : Rat := ((-31825911613 : Rat) / 274877906944)
def q11EdgeS002G014082P07AtanIndex : Nat := 1
theorem q11EdgeS002G014082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G014082P07AtanArgument = q11EdgeS002G014082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS002G014082P07AtanArgument = N3.frac (12448020366140306987) (1623748294531250000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1623748294531250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1623748294531249999 rfl
  have hInt5 : (0 : Int) * 1623748294531250000 ≤ (12448020366140306987 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12448020366140306987 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G014082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G014082P07AtanMagnitude = N3.frac (12448020366140306987) (1623748294531250000) := rfl
  have hInt8 : (1623748294531250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1623748294531250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12448020366140306987 : Int) * 1623748294531250000 = (12448020366140306987 : Int) * 1623748294531250000 := rfl
  have hBridge11 : q11EdgeS002G014082P07AtanArgument = q11EdgeS002G014082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G014082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS002G014082P07AtanMagnitude = q11EdgeS002G014082P07AtanReduced := by
  have hBridge1 : q11EdgeS002G014082P07AtanMagnitude = N3.frac (12448020366140306987) (1623748294531250000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1623748294531250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1623748294531249999 rfl
  have hInt5 : (1 : Int) * 1623748294531250000 < (12448020366140306987 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10824272071609056986 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G014082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1623748294531250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12448020366140306987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12448020366140306987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1623748294531250000 * (12448020366140306987 : Int) = (1623748294531250000 : Int) * 1 * (12448020366140306987 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G014082P07AtanMagnitude) = N3.frac (1623748294531250000) (12448020366140306987) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G014082P07AtanReduced = N3.frac (1623748294531250000) (12448020366140306987) := rfl
  have hInt14 : (12448020366140306987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12448020366140306987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1623748294531250000 : Int) * 12448020366140306987 = (1623748294531250000 : Int) * 12448020366140306987 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G014082P07AtanMagnitude) = q11EdgeS002G014082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G014082P07AtanIndex_exact : atIdx q11EdgeS002G014082P07AtanReduced = q11EdgeS002G014082P07AtanIndex := by
  have hBridge1 : q11EdgeS002G014082P07AtanReduced = N3.frac (1623748294531250000) (12448020366140306987) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (12448020366140306987 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12448020366140306986 rfl
  have hInt12 : (1 : Int) * 12448020366140306987 ≤ (1623748294531250000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 541965990109693013 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G014082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (12448020366140306987 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12448020366140306986 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1623748294531250000 : Int) * 8 < (3 : Int) * 12448020366140306987 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24354074742170920960 rfl
  have hBridge25 : q11EdgeS002G014082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G014082P07AtanIndex]
theorem q11EdgeS002G014082P07AtanRatio_exact : (q11EdgeS002G014082P07AtanReduced - (q11EdgeS002G014082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS002G014082P07AtanReduced * ((q11EdgeS002G014082P07AtanIndex : Rat) / 4)) = q11EdgeS002G014082P07AtanRatio := by
  have hBridge1 : q11EdgeS002G014082P07AtanReduced = N3.frac (1623748294531250000) (12448020366140306987) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G014082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G014082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G014082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G014082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12448020366140306987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49792081464561227948 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1623748294531250000 : Int) * 4 - (1 : Int) * 12448020366140306987) * (49792081464561227948 : Int) = (-5953027188015306987 : Int) * 12448020366140306987 * 4 := rfl
  have hBridge16 : (q11EdgeS002G014082P07AtanReduced - ((q11EdgeS002G014082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-5953027188015306987) (49792081464561227948) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12448020366140306987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12448020366140306987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1623748294531250000 : Int) * (1 : Int) * (12448020366140306987 : Int) = (405937073632812500 : Int) * 12448020366140306987 * 4 := rfl
  have hBridge22 : (q11EdgeS002G014082P07AtanReduced * ((q11EdgeS002G014082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (405937073632812500) (12448020366140306987) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (12448020366140306987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12448020366140306987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 12448020366140306987 + (405937073632812500 : Int) * 1) * (12448020366140306987 : Int) = (12853957439773119487 : Int) * 1 * 12448020366140306987 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G014082P07AtanReduced * ((q11EdgeS002G014082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (12853957439773119487) (12448020366140306987) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (49792081464561227948 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (12448020366140306987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (51415829759092477948 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12853957439773119487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-5953027188015306987 : Int) * 12448020366140306987 * (51415829759092477948 : Int) = (-5953027188015306987 : Int) * 49792081464561227948 * (12853957439773119487 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G014082P07AtanReduced - ((q11EdgeS002G014082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G014082P07AtanReduced * ((q11EdgeS002G014082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-5953027188015306987) (51415829759092477948) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G014082P07AtanRatio = N3.frac (-5953027188015306987) (51415829759092477948) := rfl
  have hInt35 : (51415829759092477948 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (51415829759092477948 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-5953027188015306987 : Int) * 51415829759092477948 = (-5953027188015306987 : Int) * 51415829759092477948 := rfl
  have hBridge38 : ((q11EdgeS002G014082P07AtanReduced - ((q11EdgeS002G014082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G014082P07AtanReduced * ((q11EdgeS002G014082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G014082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G014082P07AtanDown_exact : rdn q11EdgeS002G014082P07AtanRatio = q11EdgeS002G014082P07AtanDown := by
  have hBridge1 : q11EdgeS002G014082P07AtanRatio = N3.frac (-5953027188015306987) (51415829759092477948) := rfl
  have hInt2 : 0 < (51415829759092477948 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-127303646453 : Int) * 51415829759092477948 ≤ (-5953027188015306987 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49650790743174847532 rfl
  have hInt4 : (-5953027188015306987 : Int) * 1099511627776 < ((-127303646453 : Int)+1) * 51415829759092477948 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1765039015917630415 rfl
  have hBridge5 : (rdn q11EdgeS002G014082P07AtanRatio) = N3.frac (-127303646453) 1099511627776 := root129_rdn_cert (-127303646453 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G014082P07AtanDown = N3.frac (-127303646453) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-127303646453 : Int) * 1099511627776 = (-127303646453 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G014082P07AtanRatio) = q11EdgeS002G014082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G014082P07AtanUp_exact : rup q11EdgeS002G014082P07AtanRatio = q11EdgeS002G014082P07AtanUp := by
  have hBridge1 : q11EdgeS002G014082P07AtanRatio = N3.frac (-5953027188015306987) (51415829759092477948) := rfl
  have hInt2 : 0 < (51415829759092477948 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-127303646452 : Int)-1) * 51415829759092477948 < (-5953027188015306987 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49650790743174847531 rfl
  have hInt4 : (-5953027188015306987 : Int) * 1099511627776 ≤ (-127303646452 : Int) * 51415829759092477948 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1765039015917630416 rfl
  have hBridge5 : (rup q11EdgeS002G014082P07AtanRatio) = N3.frac (-127303646452) 1099511627776 := root129_rup_cert (-127303646452 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G014082P07AtanUp = N3.frac (-31825911613) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-127303646452 : Int) * 274877906944 = (-31825911613 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G014082P07AtanRatio) = q11EdgeS002G014082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G014082P07AtanH0 : Rat := ((8907832570256459881424202162399896798413749384102181804144257629082732872997154452262151083105132738808774588546996001707773 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G014082P07AtanH1 : Rat := ((2447409774146598619397420528156391922769014728754732408483233573752456127615895584207064508769667163 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G014082P07AtanH2 : Rat := ((1212821637759310218616947213524986202004610100674488952362615715262917833613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G014082P07AtanH3 : Rat := ((143196615589792932013091111312005670052076205158159 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G014082P07AtanH4 : Rat := ((13152328050158847146437055 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G014082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G014082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G014082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G014082P07AtanP1 : Rat := ((16206218400230419481209 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G014082P07AtanP2 : Rat := ((262641514835967016872228593228520624704101681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G014082P07AtanP3 : Rat := ((4256425750399039372220270873347700615150478830820006098470404812329 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G014082P07AtanP4 : Rat := ((68980565315331482629612177857510535168053239317661693418808769010282553498897065187025761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G014082P07AtanP5 : Rat := ((1117914106871621341964763481379839846357147713847167157893125106964325233830939219903695978706289530407338425049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G014082P07AtanP6 : Rat := ((18117160168660025418523623655166231089224311680537015426876913984023252624709722128134996628779298377769930223637931851946281710404241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G014082P07AtanH6_exact : hsum (-q11EdgeS002G014082P07AtanDown ^ 2) 6 0 = q11EdgeS002G014082P07AtanH6 := by
  have hBridge1 : q11EdgeS002G014082P07AtanDown = N3.frac (-127303646453) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-127303646453 : Int) * (-127303646453 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16206218400230419481209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082P07AtanDown * q11EdgeS002G014082P07AtanDown) = N3.frac (16206218400230419481209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P07AtanDown ^ 2) = (q11EdgeS002G014082P07AtanDown * q11EdgeS002G014082P07AtanDown) := pow_two q11EdgeS002G014082P07AtanDown
  have hBridge8 : (q11EdgeS002G014082P07AtanDown ^ 2) = N3.frac (16206218400230419481209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082P07AtanDown ^ 2)) = N3.frac (-16206218400230419481209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16206218400230419481209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G014082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G014082P07AtanH5_exact : hsum (-q11EdgeS002G014082P07AtanDown ^ 2) 5 1 = q11EdgeS002G014082P07AtanH5 := by
  have hBridge1 : q11EdgeS002G014082P07AtanDown = N3.frac (-127303646453) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-127303646453 : Int) * (-127303646453 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16206218400230419481209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082P07AtanDown * q11EdgeS002G014082P07AtanDown) = N3.frac (16206218400230419481209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P07AtanDown ^ 2) = (q11EdgeS002G014082P07AtanDown * q11EdgeS002G014082P07AtanDown) := pow_two q11EdgeS002G014082P07AtanDown
  have hBridge8 : (q11EdgeS002G014082P07AtanDown ^ 2) = N3.frac (16206218400230419481209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082P07AtanDown ^ 2)) = N3.frac (-16206218400230419481209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16206218400230419481209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-16206218400230419481209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G014082P07AtanDown ^ 2)) * q11EdgeS002G014082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G014082P07AtanDown ^ 2)) * q11EdgeS002G014082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G014082P07AtanDown ^ 2)) * q11EdgeS002G014082P07AtanH6)) = q11EdgeS002G014082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082P07AtanDown ^ 2) 5 0 q11EdgeS002G014082P07AtanH6 q11EdgeS002G014082P07AtanH5 q11EdgeS002G014082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a1348855f8766267 : q11EdgeS002G014082P07AtanH4 = N3.frac (13152328050158847146437055) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G014082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P07AtanH4_exact : hsum (-q11EdgeS002G014082P07AtanDown ^ 2) 4 2 = q11EdgeS002G014082P07AtanH4 := by
  have hBridge1 : q11EdgeS002G014082P07AtanDown = N3.frac (-127303646453) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-127303646453 : Int) * (-127303646453 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16206218400230419481209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082P07AtanDown * q11EdgeS002G014082P07AtanDown) = N3.frac (16206218400230419481209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P07AtanDown ^ 2) = (q11EdgeS002G014082P07AtanDown * q11EdgeS002G014082P07AtanDown) := pow_two q11EdgeS002G014082P07AtanDown
  have hBridge8 : (q11EdgeS002G014082P07AtanDown ^ 2) = N3.frac (16206218400230419481209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082P07AtanDown ^ 2)) = N3.frac (-16206218400230419481209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16206218400230419481209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082P07AtanH4 = N3.frac (13152328050158847146437055) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a1348855f8766267
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-16206218400230419481209 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-16206218400230419481209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G014082P07AtanDown ^ 2)) * q11EdgeS002G014082P07AtanH5) = N3.frac (-16206218400230419481209) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-16206218400230419481209 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13152328050158847146437055 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G014082P07AtanDown ^ 2)) * q11EdgeS002G014082P07AtanH5)) = N3.frac (13152328050158847146437055) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13152328050158847146437055 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13152328050158847146437055 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G014082P07AtanDown ^ 2)) * q11EdgeS002G014082P07AtanH5)) = q11EdgeS002G014082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082P07AtanDown ^ 2) 4 1 q11EdgeS002G014082P07AtanH5 q11EdgeS002G014082P07AtanH4 q11EdgeS002G014082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_16b98529eeeff73b : q11EdgeS002G014082P07AtanH3 = N3.frac (143196615589792932013091111312005670052076205158159) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G014082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P07AtanH3_exact : hsum (-q11EdgeS002G014082P07AtanDown ^ 2) 3 3 = q11EdgeS002G014082P07AtanH3 := by
  have hBridge1 : q11EdgeS002G014082P07AtanDown = N3.frac (-127303646453) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-127303646453 : Int) * (-127303646453 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16206218400230419481209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082P07AtanDown * q11EdgeS002G014082P07AtanDown) = N3.frac (16206218400230419481209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P07AtanDown ^ 2) = (q11EdgeS002G014082P07AtanDown * q11EdgeS002G014082P07AtanDown) := pow_two q11EdgeS002G014082P07AtanDown
  have hBridge8 : (q11EdgeS002G014082P07AtanDown ^ 2) = N3.frac (16206218400230419481209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082P07AtanDown ^ 2)) = N3.frac (-16206218400230419481209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16206218400230419481209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082P07AtanH3 = N3.frac (143196615589792932013091111312005670052076205158159) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_16b98529eeeff73b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082P07AtanH4 = N3.frac (13152328050158847146437055) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a1348855f8766267
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-16206218400230419481209 : Int) * (13152328050158847146437055 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-213149500852350984153383875272335556265873799495 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082P07AtanDown ^ 2)) * q11EdgeS002G014082P07AtanH4) = N3.frac (-213149500852350984153383875272335556265873799495) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-213149500852350984153383875272335556265873799495 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143196615589792932013091111312005670052076205158159 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G014082P07AtanDown ^ 2)) * q11EdgeS002G014082P07AtanH4)) = N3.frac (143196615589792932013091111312005670052076205158159) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143196615589792932013091111312005670052076205158159 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143196615589792932013091111312005670052076205158159 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G014082P07AtanDown ^ 2)) * q11EdgeS002G014082P07AtanH4)) = q11EdgeS002G014082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082P07AtanDown ^ 2) 3 2 q11EdgeS002G014082P07AtanH4 q11EdgeS002G014082P07AtanH3 q11EdgeS002G014082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_061f725d41115339 : q11EdgeS002G014082P07AtanH2 = N3.frac (1212821637759310218616947213524986202004610100674488952362615715262917833613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G014082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P07AtanH2_exact : hsum (-q11EdgeS002G014082P07AtanDown ^ 2) 2 4 = q11EdgeS002G014082P07AtanH2 := by
  have hBridge1 : q11EdgeS002G014082P07AtanDown = N3.frac (-127303646453) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-127303646453 : Int) * (-127303646453 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16206218400230419481209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082P07AtanDown * q11EdgeS002G014082P07AtanDown) = N3.frac (16206218400230419481209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P07AtanDown ^ 2) = (q11EdgeS002G014082P07AtanDown * q11EdgeS002G014082P07AtanDown) := pow_two q11EdgeS002G014082P07AtanDown
  have hBridge8 : (q11EdgeS002G014082P07AtanDown ^ 2) = N3.frac (16206218400230419481209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082P07AtanDown ^ 2)) = N3.frac (-16206218400230419481209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16206218400230419481209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082P07AtanH2 = N3.frac (1212821637759310218616947213524986202004610100674488952362615715262917833613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_061f725d41115339
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082P07AtanH3 = N3.frac (143196615589792932013091111312005670052076205158159) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_16b98529eeeff73b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-16206218400230419481209 : Int) * (143196615589792932013091111312005670052076205158159 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2320675626422024356855590897971265892767247972062997123131476446573534231 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082P07AtanDown ^ 2)) * q11EdgeS002G014082P07AtanH3) = N3.frac (-2320675626422024356855590897971265892767247972062997123131476446573534231) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2320675626422024356855590897971265892767247972062997123131476446573534231 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1212821637759310218616947213524986202004610100674488952362615715262917833613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G014082P07AtanDown ^ 2)) * q11EdgeS002G014082P07AtanH3)) = N3.frac (1212821637759310218616947213524986202004610100674488952362615715262917833613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1212821637759310218616947213524986202004610100674488952362615715262917833613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1212821637759310218616947213524986202004610100674488952362615715262917833613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G014082P07AtanDown ^ 2)) * q11EdgeS002G014082P07AtanH3)) = q11EdgeS002G014082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082P07AtanDown ^ 2) 2 3 q11EdgeS002G014082P07AtanH3 q11EdgeS002G014082P07AtanH2 q11EdgeS002G014082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_87811f3504535541 : q11EdgeS002G014082P07AtanH1 = N3.frac (2447409774146598619397420528156391922769014728754732408483233573752456127615895584207064508769667163) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G014082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P07AtanH1_exact : hsum (-q11EdgeS002G014082P07AtanDown ^ 2) 1 5 = q11EdgeS002G014082P07AtanH1 := by
  have hBridge1 : q11EdgeS002G014082P07AtanDown = N3.frac (-127303646453) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-127303646453 : Int) * (-127303646453 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16206218400230419481209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082P07AtanDown * q11EdgeS002G014082P07AtanDown) = N3.frac (16206218400230419481209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P07AtanDown ^ 2) = (q11EdgeS002G014082P07AtanDown * q11EdgeS002G014082P07AtanDown) := pow_two q11EdgeS002G014082P07AtanDown
  have hBridge8 : (q11EdgeS002G014082P07AtanDown ^ 2) = N3.frac (16206218400230419481209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082P07AtanDown ^ 2)) = N3.frac (-16206218400230419481209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16206218400230419481209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082P07AtanH1 = N3.frac (2447409774146598619397420528156391922769014728754732408483233573752456127615895584207064508769667163) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_87811f3504535541
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082P07AtanH2 = N3.frac (1212821637759310218616947213524986202004610100674488952362615715262917833613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_061f725d41115339
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-16206218400230419481209 : Int) * (1212821637759310218616947213524986202004610100674488952362615715262917833613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-19655252342052525768829542469440769597108994567201540805599483282207655660744251069456701642078117 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082P07AtanDown ^ 2)) * q11EdgeS002G014082P07AtanH2) = N3.frac (-19655252342052525768829542469440769597108994567201540805599483282207655660744251069456701642078117) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-19655252342052525768829542469440769597108994567201540805599483282207655660744251069456701642078117 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2447409774146598619397420528156391922769014728754732408483233573752456127615895584207064508769667163 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G014082P07AtanDown ^ 2)) * q11EdgeS002G014082P07AtanH2)) = N3.frac (2447409774146598619397420528156391922769014728754732408483233573752456127615895584207064508769667163) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2447409774146598619397420528156391922769014728754732408483233573752456127615895584207064508769667163 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2447409774146598619397420528156391922769014728754732408483233573752456127615895584207064508769667163 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G014082P07AtanDown ^ 2)) * q11EdgeS002G014082P07AtanH2)) = q11EdgeS002G014082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082P07AtanDown ^ 2) 1 4 q11EdgeS002G014082P07AtanH2 q11EdgeS002G014082P07AtanH1 q11EdgeS002G014082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b1b49fc1c38779e1 : q11EdgeS002G014082P07AtanH0 = N3.frac (8907832570256459881424202162399896798413749384102181804144257629082732872997154452262151083105132738808774588546996001707773) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G014082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P07AtanH0_exact : hsum (-q11EdgeS002G014082P07AtanDown ^ 2) 0 6 = q11EdgeS002G014082P07AtanH0 := by
  have hBridge1 : q11EdgeS002G014082P07AtanDown = N3.frac (-127303646453) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-127303646453 : Int) * (-127303646453 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16206218400230419481209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G014082P07AtanDown * q11EdgeS002G014082P07AtanDown) = N3.frac (16206218400230419481209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G014082P07AtanDown ^ 2) = (q11EdgeS002G014082P07AtanDown * q11EdgeS002G014082P07AtanDown) := pow_two q11EdgeS002G014082P07AtanDown
  have hBridge8 : (q11EdgeS002G014082P07AtanDown ^ 2) = N3.frac (16206218400230419481209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G014082P07AtanDown ^ 2)) = N3.frac (-16206218400230419481209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16206218400230419481209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G014082P07AtanH0 = N3.frac (8907832570256459881424202162399896798413749384102181804144257629082732872997154452262151083105132738808774588546996001707773) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b1b49fc1c38779e1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G014082P07AtanH1 = N3.frac (2447409774146598619397420528156391922769014728754732408483233573752456127615895584207064508769667163) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_87811f3504535541
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-16206218400230419481209 : Int) * (2447409774146598619397420528156391922769014728754732408483233573752456127615895584207064508769667163 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-39663257314678381733557768590539346138681188051077667813977041330611137291200287129570066010544847116629902338574062840067 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G014082P07AtanDown ^ 2)) * q11EdgeS002G014082P07AtanH1) = N3.frac (-39663257314678381733557768590539346138681188051077667813977041330611137291200287129570066010544847116629902338574062840067) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-39663257314678381733557768590539346138681188051077667813977041330611137291200287129570066010544847116629902338574062840067 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8907832570256459881424202162399896798413749384102181804144257629082732872997154452262151083105132738808774588546996001707773 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G014082P07AtanDown ^ 2)) * q11EdgeS002G014082P07AtanH1)) = N3.frac (8907832570256459881424202162399896798413749384102181804144257629082732872997154452262151083105132738808774588546996001707773) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8907832570256459881424202162399896798413749384102181804144257629082732872997154452262151083105132738808774588546996001707773 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8907832570256459881424202162399896798413749384102181804144257629082732872997154452262151083105132738808774588546996001707773 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G014082P07AtanDown ^ 2)) * q11EdgeS002G014082P07AtanH1)) = q11EdgeS002G014082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G014082P07AtanDown ^ 2) 0 5 q11EdgeS002G014082P07AtanH1 q11EdgeS002G014082P07AtanH0 q11EdgeS002G014082P07AtanH1_exact hBridge33
theorem q11EdgeS002G014082P07AtanP0_exact : (q11EdgeS002G014082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G014082P07AtanP0 := by
  have hBridge1 : q11EdgeS002G014082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G014082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4ea6e172f81c5fb6 : q11EdgeS002G014082P07AtanP1 = N3.frac (16206218400230419481209) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G014082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P07AtanP1_exact : (q11EdgeS002G014082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G014082P07AtanP1 := by
  have hBridge1 : q11EdgeS002G014082P07AtanP1 = N3.frac (16206218400230419481209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4ea6e172f81c5fb6
  have hBridge2 : q11EdgeS002G014082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G014082P07AtanDown = N3.frac (-127303646453) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-127303646453 : Int) * (-127303646453 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16206218400230419481209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G014082P07AtanDown * q11EdgeS002G014082P07AtanDown) = N3.frac (16206218400230419481209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P07AtanDown ^ 2) = (q11EdgeS002G014082P07AtanDown * q11EdgeS002G014082P07AtanDown) := pow_two q11EdgeS002G014082P07AtanDown
  have hBridge10 : (q11EdgeS002G014082P07AtanDown ^ 2) = N3.frac (16206218400230419481209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (16206218400230419481209 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16206218400230419481209 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P07AtanP0 * (q11EdgeS002G014082P07AtanDown ^ 2)) = N3.frac (16206218400230419481209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16206218400230419481209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (16206218400230419481209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082P07AtanP0 * (q11EdgeS002G014082P07AtanDown ^ 2)) = q11EdgeS002G014082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P07AtanDown ^ 2) 0 q11EdgeS002G014082P07AtanP0 q11EdgeS002G014082P07AtanP1 q11EdgeS002G014082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c65a6a635e9b406e : q11EdgeS002G014082P07AtanP2 = N3.frac (262641514835967016872228593228520624704101681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G014082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P07AtanP2_exact : (q11EdgeS002G014082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G014082P07AtanP2 := by
  have hBridge1 : q11EdgeS002G014082P07AtanP2 = N3.frac (262641514835967016872228593228520624704101681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c65a6a635e9b406e
  have hBridge2 : q11EdgeS002G014082P07AtanP1 = N3.frac (16206218400230419481209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4ea6e172f81c5fb6
  have hBridge3 : q11EdgeS002G014082P07AtanDown = N3.frac (-127303646453) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-127303646453 : Int) * (-127303646453 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16206218400230419481209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G014082P07AtanDown * q11EdgeS002G014082P07AtanDown) = N3.frac (16206218400230419481209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P07AtanDown ^ 2) = (q11EdgeS002G014082P07AtanDown * q11EdgeS002G014082P07AtanDown) := pow_two q11EdgeS002G014082P07AtanDown
  have hBridge10 : (q11EdgeS002G014082P07AtanDown ^ 2) = N3.frac (16206218400230419481209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16206218400230419481209 : Int) * (16206218400230419481209 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (262641514835967016872228593228520624704101681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P07AtanP1 * (q11EdgeS002G014082P07AtanDown ^ 2)) = N3.frac (262641514835967016872228593228520624704101681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (262641514835967016872228593228520624704101681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (262641514835967016872228593228520624704101681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082P07AtanP1 * (q11EdgeS002G014082P07AtanDown ^ 2)) = q11EdgeS002G014082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P07AtanDown ^ 2) 1 q11EdgeS002G014082P07AtanP1 q11EdgeS002G014082P07AtanP2 q11EdgeS002G014082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4f50f28e87e7a4ec : q11EdgeS002G014082P07AtanP3 = N3.frac (4256425750399039372220270873347700615150478830820006098470404812329) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G014082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P07AtanP3_exact : (q11EdgeS002G014082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G014082P07AtanP3 := by
  have hBridge1 : q11EdgeS002G014082P07AtanP3 = N3.frac (4256425750399039372220270873347700615150478830820006098470404812329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4f50f28e87e7a4ec
  have hBridge2 : q11EdgeS002G014082P07AtanP2 = N3.frac (262641514835967016872228593228520624704101681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c65a6a635e9b406e
  have hBridge3 : q11EdgeS002G014082P07AtanDown = N3.frac (-127303646453) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-127303646453 : Int) * (-127303646453 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16206218400230419481209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G014082P07AtanDown * q11EdgeS002G014082P07AtanDown) = N3.frac (16206218400230419481209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P07AtanDown ^ 2) = (q11EdgeS002G014082P07AtanDown * q11EdgeS002G014082P07AtanDown) := pow_two q11EdgeS002G014082P07AtanDown
  have hBridge10 : (q11EdgeS002G014082P07AtanDown ^ 2) = N3.frac (16206218400230419481209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (262641514835967016872228593228520624704101681 : Int) * (16206218400230419481209 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4256425750399039372220270873347700615150478830820006098470404812329 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P07AtanP2 * (q11EdgeS002G014082P07AtanDown ^ 2)) = N3.frac (4256425750399039372220270873347700615150478830820006098470404812329) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4256425750399039372220270873347700615150478830820006098470404812329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4256425750399039372220270873347700615150478830820006098470404812329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082P07AtanP2 * (q11EdgeS002G014082P07AtanDown ^ 2)) = q11EdgeS002G014082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P07AtanDown ^ 2) 2 q11EdgeS002G014082P07AtanP2 q11EdgeS002G014082P07AtanP3 q11EdgeS002G014082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cd8af5dca4c50cec : q11EdgeS002G014082P07AtanP4 = N3.frac (68980565315331482629612177857510535168053239317661693418808769010282553498897065187025761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G014082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P07AtanP4_exact : (q11EdgeS002G014082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G014082P07AtanP4 := by
  have hBridge1 : q11EdgeS002G014082P07AtanP4 = N3.frac (68980565315331482629612177857510535168053239317661693418808769010282553498897065187025761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cd8af5dca4c50cec
  have hBridge2 : q11EdgeS002G014082P07AtanP3 = N3.frac (4256425750399039372220270873347700615150478830820006098470404812329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4f50f28e87e7a4ec
  have hBridge3 : q11EdgeS002G014082P07AtanDown = N3.frac (-127303646453) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-127303646453 : Int) * (-127303646453 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16206218400230419481209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G014082P07AtanDown * q11EdgeS002G014082P07AtanDown) = N3.frac (16206218400230419481209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P07AtanDown ^ 2) = (q11EdgeS002G014082P07AtanDown * q11EdgeS002G014082P07AtanDown) := pow_two q11EdgeS002G014082P07AtanDown
  have hBridge10 : (q11EdgeS002G014082P07AtanDown ^ 2) = N3.frac (16206218400230419481209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4256425750399039372220270873347700615150478830820006098470404812329 : Int) * (16206218400230419481209 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (68980565315331482629612177857510535168053239317661693418808769010282553498897065187025761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P07AtanP3 * (q11EdgeS002G014082P07AtanDown ^ 2)) = N3.frac (68980565315331482629612177857510535168053239317661693418808769010282553498897065187025761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (68980565315331482629612177857510535168053239317661693418808769010282553498897065187025761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (68980565315331482629612177857510535168053239317661693418808769010282553498897065187025761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082P07AtanP3 * (q11EdgeS002G014082P07AtanDown ^ 2)) = q11EdgeS002G014082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P07AtanDown ^ 2) 3 q11EdgeS002G014082P07AtanP3 q11EdgeS002G014082P07AtanP4 q11EdgeS002G014082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d47e992a58500429 : q11EdgeS002G014082P07AtanP5 = N3.frac (1117914106871621341964763481379839846357147713847167157893125106964325233830939219903695978706289530407338425049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G014082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P07AtanP5_exact : (q11EdgeS002G014082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G014082P07AtanP5 := by
  have hBridge1 : q11EdgeS002G014082P07AtanP5 = N3.frac (1117914106871621341964763481379839846357147713847167157893125106964325233830939219903695978706289530407338425049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d47e992a58500429
  have hBridge2 : q11EdgeS002G014082P07AtanP4 = N3.frac (68980565315331482629612177857510535168053239317661693418808769010282553498897065187025761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cd8af5dca4c50cec
  have hBridge3 : q11EdgeS002G014082P07AtanDown = N3.frac (-127303646453) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-127303646453 : Int) * (-127303646453 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16206218400230419481209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G014082P07AtanDown * q11EdgeS002G014082P07AtanDown) = N3.frac (16206218400230419481209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P07AtanDown ^ 2) = (q11EdgeS002G014082P07AtanDown * q11EdgeS002G014082P07AtanDown) := pow_two q11EdgeS002G014082P07AtanDown
  have hBridge10 : (q11EdgeS002G014082P07AtanDown ^ 2) = N3.frac (16206218400230419481209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (68980565315331482629612177857510535168053239317661693418808769010282553498897065187025761 : Int) * (16206218400230419481209 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1117914106871621341964763481379839846357147713847167157893125106964325233830939219903695978706289530407338425049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P07AtanP4 * (q11EdgeS002G014082P07AtanDown ^ 2)) = N3.frac (1117914106871621341964763481379839846357147713847167157893125106964325233830939219903695978706289530407338425049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1117914106871621341964763481379839846357147713847167157893125106964325233830939219903695978706289530407338425049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1117914106871621341964763481379839846357147713847167157893125106964325233830939219903695978706289530407338425049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082P07AtanP4 * (q11EdgeS002G014082P07AtanDown ^ 2)) = q11EdgeS002G014082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P07AtanDown ^ 2) 4 q11EdgeS002G014082P07AtanP4 q11EdgeS002G014082P07AtanP5 q11EdgeS002G014082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0691c9b7701b1f95 : q11EdgeS002G014082P07AtanP6 = N3.frac (18117160168660025418523623655166231089224311680537015426876913984023252624709722128134996628779298377769930223637931851946281710404241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G014082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P07AtanP6_exact : (q11EdgeS002G014082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G014082P07AtanP6 := by
  have hBridge1 : q11EdgeS002G014082P07AtanP6 = N3.frac (18117160168660025418523623655166231089224311680537015426876913984023252624709722128134996628779298377769930223637931851946281710404241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0691c9b7701b1f95
  have hBridge2 : q11EdgeS002G014082P07AtanP5 = N3.frac (1117914106871621341964763481379839846357147713847167157893125106964325233830939219903695978706289530407338425049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d47e992a58500429
  have hBridge3 : q11EdgeS002G014082P07AtanDown = N3.frac (-127303646453) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-127303646453 : Int) * (-127303646453 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16206218400230419481209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G014082P07AtanDown * q11EdgeS002G014082P07AtanDown) = N3.frac (16206218400230419481209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G014082P07AtanDown ^ 2) = (q11EdgeS002G014082P07AtanDown * q11EdgeS002G014082P07AtanDown) := pow_two q11EdgeS002G014082P07AtanDown
  have hBridge10 : (q11EdgeS002G014082P07AtanDown ^ 2) = N3.frac (16206218400230419481209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1117914106871621341964763481379839846357147713847167157893125106964325233830939219903695978706289530407338425049 : Int) * (16206218400230419481209 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (18117160168660025418523623655166231089224311680537015426876913984023252624709722128134996628779298377769930223637931851946281710404241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G014082P07AtanP5 * (q11EdgeS002G014082P07AtanDown ^ 2)) = N3.frac (18117160168660025418523623655166231089224311680537015426876913984023252624709722128134996628779298377769930223637931851946281710404241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18117160168660025418523623655166231089224311680537015426876913984023252624709722128134996628779298377769930223637931851946281710404241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (18117160168660025418523623655166231089224311680537015426876913984023252624709722128134996628779298377769930223637931851946281710404241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G014082P07AtanP5 * (q11EdgeS002G014082P07AtanDown ^ 2)) = q11EdgeS002G014082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G014082P07AtanDown ^ 2) 5 q11EdgeS002G014082P07AtanP5 q11EdgeS002G014082P07AtanP6 q11EdgeS002G014082P07AtanP5_exact hBridge19
def q11EdgeS002G014082P07AtanSeries : QI := ⟨((-17821977646369654181428724961917214974577899838488050447212456511337448875169001082747504639085648875242604664226858314592526247084257409488863293033503847275117 : Rat) / (45045 * 2 ^ 520)), ((-17821977646213051800748535846649059214892698495621781979391826743769933337387511583022684941977494545990760454254416204432034622031207235905801707740009662588307 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G014082P07AtanShifted : QI := ⟨((1912571211521595149830900230310277550973909770370239125035365948803056494951518080308030790347505151980888700937406587824510305671527532849432754522513784426170610590375940899 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1912571211536529916694667274937346935958551900684197276403748543928490486378716786576706831931930291038019982693429740232103454608722302597485708742612415417853368645526285533 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G014082P07AtanPositive : QI := ⟨((21248801766923967013278301352928051520970880913247729281484033782744126667805984866031899115767957060448656843304423354178125760851009792809618063236002528725631551086619726627 : Rat) / (4295825958251953125 * 2 ^ 520)), ((21248801766938901780215793337521461761222895108508487034758215698351565585954321002138520330781906482168146575714856682965149755131467534256976113116655863482357900904401792221 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G014082P07AtanValue : QI := ⟨((792245630505 : Rat) / 549755813888), ((396122815253 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_204672299ce1758e : q11EdgeS002G014082P07AtanSeries.lo = N3.frac (-17821977646369654181428724961917214974577899838488050447212456511337448875169001082747504639085648875242604664226858314592526247084257409488863293033503847275117) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G014082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c8ce45f5706e1f49 : q11EdgeS002G014082P07AtanSeries.hi = N3.frac (-17821977646213051800748535846649059214892698495621781979391826743769933337387511583022684941977494545990760454254416204432034622031207235905801707740009662588307) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G014082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P07AtanSeries_exact : atser q11EdgeS002G014082P07AtanRatio = q11EdgeS002G014082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G014082P07AtanRatio q11EdgeS002G014082P07AtanDown q11EdgeS002G014082P07AtanUp q11EdgeS002G014082P07AtanH0 q11EdgeS002G014082P07AtanP6 q11EdgeS002G014082P07AtanSeries
    q11EdgeS002G014082P07AtanDown_exact q11EdgeS002G014082P07AtanUp_exact q11EdgeS002G014082P07AtanH0_exact q11EdgeS002G014082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082P07AtanDown = N3.frac (-127303646453) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G014082P07AtanUp = N3.frac (-31825911613) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G014082P07AtanH0 = N3.frac (8907832570256459881424202162399896798413749384102181804144257629082732872997154452262151083105132738808774588546996001707773) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b1b49fc1c38779e1
  have hBridge7 : q11EdgeS002G014082P07AtanP6 = N3.frac (18117160168660025418523623655166231089224311680537015426876913984023252624709722128134996628779298377769930223637931851946281710404241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0691c9b7701b1f95
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-127303646453 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127303646452 rfl
  have hBridge11 : q11EdgeS002G014082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-127303646453 : Int) * (8907832570256459881424202162399896798413749384102181804144257629082732872997154452262151083105132738808774588546996001707773 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-1133999568186446652284204934199754552028950562807890651220710263422896236351070700865815747556886839610947832594557321976610918213979169 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G014082P07AtanDown * q11EdgeS002G014082P07AtanH0) = N3.frac (-1133999568186446652284204934199754552028950562807890651220710263422896236351070700865815747556886839610947832594557321976610918213979169) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G014082P07AtanDown) = N3.frac (127303646453) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-127303646453) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (127303646453 : Int) * (18117160168660025418523623655166231089224311680537015426876913984023252624709722128134996628779298377769930223637931851946281710404241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2306380552843469726633724743025709469527108872191362493082945531769787842667150757551968375086466685649019631764482499960276986809241627975807173 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G014082P07AtanDown) * q11EdgeS002G014082P07AtanP6) = N3.frac (2306380552843469726633724743025709469527108872191362493082945531769787842667150757551968375086466685649019631764482499960276986809241627975807173) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2306380552843469726633724743025709469527108872191362493082945531769787842667150757551968375086466685649019631764482499960276986809241627975807173 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2306380552843469726633724743025709469527108872191362493082945531769787842667150757551968375086466685649019631764482499960276986809241627975807173 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G014082P07AtanDown) * q11EdgeS002G014082P07AtanP6) / (13 : Rat)) = N3.frac (2306380552843469726633724743025709469527108872191362493082945531769787842667150757551968375086466685649019631764482499960276986809241627975807173) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-1133999568186446652284204934199754552028950562807890651220710263422896236351070700865815747556886839610947832594557321976610918213979169 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2306380552843469726633724743025709469527108872191362493082945531769787842667150757551968375086466685649019631764482499960276986809241627975807173 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-17821977646369654181428724961917214974577899838488050447212456511337448875169001082747504639085648875242604664226858314592526247084257409488863293033503847275117 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G014082P07AtanDown * q11EdgeS002G014082P07AtanH0) - (((-q11EdgeS002G014082P07AtanDown) * q11EdgeS002G014082P07AtanP6) / (13 : Rat))) = N3.frac (-17821977646369654181428724961917214974577899838488050447212456511337448875169001082747504639085648875242604664226858314592526247084257409488863293033503847275117) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-1133999568186446652284204934199754552028950562807890651220710263422896236351070700865815747556886839610947832594557321976610918213979169 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2306380552843469726633724743025709469527108872191362493082945531769787842667150757551968375086466685649019631764482499960276986809241627975807173 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-17821977646353670964197519716711643262108731671864227582728170369260384062633836452997821284335813734403255450095310608544398383359532689970275248551631503566227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G014082P07AtanDown * q11EdgeS002G014082P07AtanH0) + (((-q11EdgeS002G014082P07AtanDown) * q11EdgeS002G014082P07AtanP6) / (13 : Rat))) = N3.frac (-17821977646353670964197519716711643262108731671864227582728170369260384062633836452997821284335813734403255450095310608544398383359532689970275248551631503566227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-31825911613 : Int) * 1099511627776 - (-127303646453 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS002G014082P07AtanUp - q11EdgeS002G014082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-17821977646353670964197519716711643262108731671864227582728170369260384062633836452997821284335813734403255450095310608544398383359532689970275248551631503566227 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-17821977646213051800748535846649059214892698495621781979391826743769933337387511583022684941977494545990760454254416204432034622031207235905801707740009662588307 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G014082P07AtanDown * q11EdgeS002G014082P07AtanH0) + (((-q11EdgeS002G014082P07AtanDown) * q11EdgeS002G014082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G014082P07AtanUp - q11EdgeS002G014082P07AtanDown)) = N3.frac (-17821977646213051800748535846649059214892698495621781979391826743769933337387511583022684941977494545990760454254416204432034622031207235905801707740009662588307) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G014082P07AtanSeries.lo = N3.frac (-17821977646369654181428724961917214974577899838488050447212456511337448875169001082747504639085648875242604664226858314592526247084257409488863293033503847275117) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_204672299ce1758e
  have hBridge53 : q11EdgeS002G014082P07AtanSeries.hi = N3.frac (-17821977646213051800748535846649059214892698495621781979391826743769933337387511583022684941977494545990760454254416204432034622031207235905801707740009662588307) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c8ce45f5706e1f49
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-17821977646369654181428724961917214974577899838488050447212456511337448875169001082747504639085648875242604664226858314592526247084257409488863293033503847275117 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-17821977646369654181428724961917214974577899838488050447212456511337448875169001082747504639085648875242604664226858314592526247084257409488863293033503847275117 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G014082P07AtanDown * q11EdgeS002G014082P07AtanH0) - (((-q11EdgeS002G014082P07AtanDown) * q11EdgeS002G014082P07AtanP6) / (13 : Rat))) = q11EdgeS002G014082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-17821977646213051800748535846649059214892698495621781979391826743769933337387511583022684941977494545990760454254416204432034622031207235905801707740009662588307 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-17821977646213051800748535846649059214892698495621781979391826743769933337387511583022684941977494545990760454254416204432034622031207235905801707740009662588307 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G014082P07AtanDown * q11EdgeS002G014082P07AtanH0) + (((-q11EdgeS002G014082P07AtanDown) * q11EdgeS002G014082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G014082P07AtanUp - q11EdgeS002G014082P07AtanDown)) = q11EdgeS002G014082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_7c0c0696d62be0c3 : q11EdgeS002G014082P07AtanShifted.lo = N3.frac (1912571211521595149830900230310277550973909770370239125035365948803056494951518080308030790347505151980888700937406587824510305671527532849432754522513784426170610590375940899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G014082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b281c0b8f83af98d : q11EdgeS002G014082P07AtanShifted.hi = N3.frac (1912571211536529916694667274937346935958551900684197276403748543928490486378716786576706831931930291038019982693429740232103454608722302597485708742612415417853368645526285533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G014082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P07AtanShifted_exact : atanS q11EdgeS002G014082P07AtanReduced = q11EdgeS002G014082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G014082P07AtanReduced q11EdgeS002G014082P07AtanRatio q11EdgeS002G014082P07AtanIndex q11EdgeS002G014082P07AtanSeries q11EdgeS002G014082P07AtanShifted
    q11EdgeS002G014082P07AtanIndex_exact q11EdgeS002G014082P07AtanRatio_exact q11EdgeS002G014082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G014082P07AtanSeries.lo = N3.frac (-17821977646369654181428724961917214974577899838488050447212456511337448875169001082747504639085648875242604664226858314592526247084257409488863293033503847275117) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_204672299ce1758e
  have hBridge9 : q11EdgeS002G014082P07AtanSeries.hi = N3.frac (-17821977646213051800748535846649059214892698495621781979391826743769933337387511583022684941977494545990760454254416204432034622031207235905801707740009662588307) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c8ce45f5706e1f49
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-17821977646369654181428724961917214974577899838488050447212456511337448875169001082747504639085648875242604664226858314592526247084257409488863293033503847275117 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (1912571211521595149830900230310277550973909770370239125035365948803056494951518080308030790347505151980888700937406587824510305671527532849432754522513784426170610590375940899 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G014082P07AtanSeries.lo) = N3.frac (1912571211521595149830900230310277550973909770370239125035365948803056494951518080308030790347505151980888700937406587824510305671527532849432754522513784426170610590375940899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-17821977646213051800748535846649059214892698495621781979391826743769933337387511583022684941977494545990760454254416204432034622031207235905801707740009662588307 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (1912571211536529916694667274937346935958551900684197276403748543928490486378716786576706831931930291038019982693429740232103454608722302597485708742612415417853368645526285533 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G014082P07AtanSeries.hi) = N3.frac (1912571211536529916694667274937346935958551900684197276403748543928490486378716786576706831931930291038019982693429740232103454608722302597485708742612415417853368645526285533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G014082P07AtanShifted.lo = N3.frac (1912571211521595149830900230310277550973909770370239125035365948803056494951518080308030790347505151980888700937406587824510305671527532849432754522513784426170610590375940899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c0c0696d62be0c3
  have hBridge21 : q11EdgeS002G014082P07AtanShifted.hi = N3.frac (1912571211536529916694667274937346935958551900684197276403748543928490486378716786576706831931930291038019982693429740232103454608722302597485708742612415417853368645526285533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b281c0b8f83af98d
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1912571211521595149830900230310277550973909770370239125035365948803056494951518080308030790347505151980888700937406587824510305671527532849432754522513784426170610590375940899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1912571211521595149830900230310277550973909770370239125035365948803056494951518080308030790347505151980888700937406587824510305671527532849432754522513784426170610590375940899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G014082P07AtanSeries.lo) = q11EdgeS002G014082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1912571211536529916694667274937346935958551900684197276403748543928490486378716786576706831931930291038019982693429740232103454608722302597485708742612415417853368645526285533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1912571211536529916694667274937346935958551900684197276403748543928490486378716786576706831931930291038019982693429740232103454608722302597485708742612415417853368645526285533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G014082P07AtanSeries.hi) = q11EdgeS002G014082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G014082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_f49363bbcad6f5eb : q11EdgeS002G014082P07AtanPositive.lo = N3.frac (21248801766923967013278301352928051520970880913247729281484033782744126667805984866031899115767957060448656843304423354178125760851009792809618063236002528725631551086619726627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G014082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_30841a37feaa3fd4 : q11EdgeS002G014082P07AtanPositive.hi = N3.frac (21248801766938901780215793337521461761222895108508487034758215698351565585954321002138520330781906482168146575714856682965149755131467534256976113116655863482357900904401792221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G014082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G014082P07AtanPositive_exact : atanP q11EdgeS002G014082P07AtanMagnitude = q11EdgeS002G014082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G014082P07AtanMagnitude q11EdgeS002G014082P07AtanReduced q11EdgeS002G014082P07AtanShifted q11EdgeS002G014082P07AtanPositive
    q11EdgeS002G014082P07AtanReduced_exact q11EdgeS002G014082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082P07AtanMagnitude = N3.frac (12448020366140306987) (1623748294531250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1623748294531250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1623748294531249999 rfl
  have hInt7 : (1 : Int) * 1623748294531250000 < (12448020366140306987 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10824272071609056986 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G014082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G014082P07AtanShifted.lo = N3.frac (1912571211521595149830900230310277550973909770370239125035365948803056494951518080308030790347505151980888700937406587824510305671527532849432754522513784426170610590375940899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c0c0696d62be0c3
  have hBridge24 : q11EdgeS002G014082P07AtanShifted.hi = N3.frac (1912571211536529916694667274937346935958551900684197276403748543928490486378716786576706831931930291038019982693429740232103454608722302597485708742612415417853368645526285533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b281c0b8f83af98d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (1912571211536529916694667274937346935958551900684197276403748543928490486378716786576706831931930291038019982693429740232103454608722302597485708742612415417853368645526285533 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21248801766923967013278301352928051520970880913247729281484033782744126667805984866031899115767957060448656843304423354178125760851009792809618063236002528725631551086619726627 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G014082P07AtanShifted.hi) = N3.frac (21248801766923967013278301352928051520970880913247729281484033782744126667805984866031899115767957060448656843304423354178125760851009792809618063236002528725631551086619726627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (1912571211521595149830900230310277550973909770370239125035365948803056494951518080308030790347505151980888700937406587824510305671527532849432754522513784426170610590375940899 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21248801766938901780215793337521461761222895108508487034758215698351565585954321002138520330781906482168146575714856682965149755131467534256976113116655863482357900904401792221 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G014082P07AtanShifted.lo) = N3.frac (21248801766938901780215793337521461761222895108508487034758215698351565585954321002138520330781906482168146575714856682965149755131467534256976113116655863482357900904401792221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G014082P07AtanPositive.lo = N3.frac (21248801766923967013278301352928051520970880913247729281484033782744126667805984866031899115767957060448656843304423354178125760851009792809618063236002528725631551086619726627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f49363bbcad6f5eb
  have hBridge46 : q11EdgeS002G014082P07AtanPositive.hi = N3.frac (21248801766938901780215793337521461761222895108508487034758215698351565585954321002138520330781906482168146575714856682965149755131467534256976113116655863482357900904401792221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_30841a37feaa3fd4
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (21248801766923967013278301352928051520970880913247729281484033782744126667805984866031899115767957060448656843304423354178125760851009792809618063236002528725631551086619726627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21248801766923967013278301352928051520970880913247729281484033782744126667805984866031899115767957060448656843304423354178125760851009792809618063236002528725631551086619726627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G014082P07AtanShifted.hi) = q11EdgeS002G014082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (21248801766938901780215793337521461761222895108508487034758215698351565585954321002138520330781906482168146575714856682965149755131467534256976113116655863482357900904401792221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21248801766938901780215793337521461761222895108508487034758215698351565585954321002138520330781906482168146575714856682965149755131467534256976113116655863482357900904401792221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G014082P07AtanShifted.lo) = q11EdgeS002G014082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G014082P07AtanValue_exact : atanI q11EdgeS002G014082P07AtanArgument = q11EdgeS002G014082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G014082P07AtanArgument q11EdgeS002G014082P07AtanMagnitude q11EdgeS002G014082P07AtanPositive q11EdgeS002G014082P07AtanValue
    q11EdgeS002G014082P07AtanMagnitude_exact q11EdgeS002G014082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082P07AtanArgument = N3.frac (12448020366140306987) (1623748294531250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1623748294531250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1623748294531249999 rfl
  have hInt7 : (0 : Int) * 1623748294531250000 ≤ (12448020366140306987 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12448020366140306987 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G014082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G014082P07AtanPositive.lo = N3.frac (21248801766923967013278301352928051520970880913247729281484033782744126667805984866031899115767957060448656843304423354178125760851009792809618063236002528725631551086619726627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f49363bbcad6f5eb
  have hBridge10 : q11EdgeS002G014082P07AtanPositive.hi = N3.frac (21248801766938901780215793337521461761222895108508487034758215698351565585954321002138520330781906482168146575714856682965149755131467534256976113116655863482357900904401792221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_30841a37feaa3fd4
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1584491261010 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (21248801766923967013278301352928051520970880913247729281484033782744126667805984866031899115767957060448656843304423354178125760851009792809618063236002528725631551086619726627 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9322183580901347377761034137492964315038794338750716332339893704873834586350379111393517991795441847081821679046113183931975353236563259072814379001791708872957197164899991552 rfl
  have hInt13 : (21248801766923967013278301352928051520970880913247729281484033782744126667805984866031899115767957060448656843304423354178125760851009792809618063236002528725631551086619726627 : Int) * 1099511627776 < ((1584491261010 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5422804412366823675713378851866956066121069757650269011887592262715200099554477421078172139086593428804347389606481155929043778874377493935903973524552483127042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS002G014082P07AtanPositive.lo) = N3.frac (1584491261010) 1099511627776 := root129_rdn_cert (1584491261010 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1584491261012 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (21248801766938901780215793337521461761222895108508487034758215698351565585954321002138520330781906482168146575714856682965149755131467534256976113116655863482357900904401792221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10998145493530174747539827930572408227693392320058082652389432445054292737038901790364247082243451117909866070536470422146361386290814145038246655206273370013317128443444330495 rfl
  have hInt17 : (21248801766938901780215793337521461761222895108508487034758215698351565585954321002138520330781906482168146575714856682965149755131467534256976113116655863482357900904401792221 : Int) * 1099511627776 ≤ (1584491261012 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3746842499737996305934585058787512153466471776342902691838053522534741948865954742107443048638584157976302998116123917714657745820126607970471697320070821986682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS002G014082P07AtanPositive.hi) = N3.frac (1584491261012) 1099511627776 := root129_rup_cert (1584491261012 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G014082P07AtanValue.lo = N3.frac (792245630505) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G014082P07AtanValue.hi = N3.frac (396122815253) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1584491261010 : Int) * 549755813888 = (792245630505 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G014082P07AtanPositive.lo) = q11EdgeS002G014082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1584491261012 : Int) * 274877906944 = (396122815253 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G014082P07AtanPositive.hi) = q11EdgeS002G014082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G014082P07 : EV := ⟨⟨((-789311311795 : Rat) / 1099511627776), ((-49331956987 : Rat) / 68719476736)⟩, ⟨((540676094737 : Rat) / 2199023255552), ((135169023685 : Rat) / 549755813888)⟩, ⟨((792245630505 : Rat) / 549755813888), ((396122815253 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G014082P07AtU_exact : edge q11EdgeS002G014082P07U q11EdgeS002G014082Y = q11EdgeS002G014082P07 := by
  refine q11Edge082_exact q11EdgeS002G014082P07U q11EdgeS002G014082Y q11EdgeS002G014082P07LogArgument q11EdgeS002G014082P07AtanArgument q11EdgeS002G014082P07LogValue q11EdgeS002G014082P07AtanValue q11EdgeS002G014082P07
    q11EdgeS002G014082P07LogArgument_exact q11EdgeS002G014082P07AtanArgument_exact q11EdgeS002G014082P07LogValue_exact q11EdgeS002G014082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G014082P07U = N3.frac (12448020366140306987) (9817108303685455625) := rfl
  have hBridge5 : q11EdgeS002G014082Y = N3.frac (2597997271250000) (15707373285896729) := rfl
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
  have hInt17 : 0 < (9817108303685455625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9817108303685455624 rfl
  have hInt18 : (0 : Int) * 9817108303685455625 ≤ (12448020366140306987 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12448020366140306987 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G014082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15707373285896729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15707373285896728 rfl
  have hInt22 : (0 : Int) * 15707373285896729 ≤ (2597997271250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2597997271250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G014082P07LogValue.lo = N3.frac (540676094737) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G014082P07LogValue.hi = N3.frac (135169023685) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (540676094737 : Int) * (2199023255552 : Int) = (540676094737 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P07LogValue.lo) = N3.frac (540676094737) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (135169023685 : Int) * (549755813888 : Int) = (135169023685 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P07LogValue.hi) = N3.frac (135169023685) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G014082P07AtanValue.lo = N3.frac (792245630505) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G014082P07AtanValue.hi = N3.frac (396122815253) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((540676094737 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1658347160815 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1658347160815) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (9817108303685455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4317609892415392581655986176000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12448020366140306987 : Int) * (-1658347160815 : Int) * (4317609892415392581655986176000 : Int) = (-4128627846391214970364791422881 : Int) * 9817108303685455625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G014082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P07LogValue.lo) - (1 : Rat))) = N3.frac (-4128627846391214970364791422881) (4317609892415392581655986176000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15707373285896729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (539701236551924072706998272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2597997271250000 : Int) * (792245630505 : Int) * (539701236551924072706998272 : Int) = (128640749138232859967578125 : Int) * 15707373285896729 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G014082Y * q11EdgeS002G014082P07AtanValue.lo) = N3.frac (128640749138232859967578125) (539701236551924072706998272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4317609892415392581655986176000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (539701236551924072706998272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (4317609892415392581655986176000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4128627846391214970364791422881 : Int) * 539701236551924072706998272 + (128640749138232859967578125 : Int) * 4317609892415392581655986176000) * (4317609892415392581655986176000 : Int) = (-3099501853285352090624166422881 : Int) * 4317609892415392581655986176000 * 539701236551924072706998272 := rfl
  have hBridge57 : ((q11EdgeS002G014082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082P07AtanValue.lo)) = N3.frac (-3099501853285352090624166422881) (4317609892415392581655986176000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((135169023685 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-414586790203 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P07LogValue.hi) - (1 : Rat)) = N3.frac (-414586790203) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (9817108303685455625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5397012365519240727069982720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12448020366140306987 : Int) * (-414586790203 : Int) * (5397012365519240727069982720000 : Int) = (-5160784807979682697681384048361 : Int) * 9817108303685455625 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G014082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P07LogValue.hi) - (1 : Rat))) = N3.frac (-5160784807979682697681384048361) (5397012365519240727069982720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15707373285896729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (269850618275962036353499136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2597997271250000 : Int) * (396122815253 : Int) * (269850618275962036353499136 : Int) = (64320374569197617398515625 : Int) * 15707373285896729 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G014082Y * q11EdgeS002G014082P07AtanValue.hi) = N3.frac (64320374569197617398515625) (269850618275962036353499136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5397012365519240727069982720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (269850618275962036353499136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5397012365519240727069982720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5160784807979682697681384048361 : Int) * 269850618275962036353499136 + (64320374569197617398515625 : Int) * 5397012365519240727069982720000) * (5397012365519240727069982720000 : Int) = (-3874377316595730349711071548361 : Int) * 5397012365519240727069982720000 * 269850618275962036353499136 := rfl
  have hBridge77 : ((q11EdgeS002G014082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082P07AtanValue.hi)) = N3.frac (-3874377316595730349711071548361) (5397012365519240727069982720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (4317609892415392581655986176000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-789311311795 : Int) * 4317609892415392581655986176000 ≤ (-3099501853285352090624166422881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 956129097336210527934264377344 rfl
  have hInt80 : (-3099501853285352090624166422881 : Int) * 1099511627776 < ((-789311311795 : Int)+1) * 4317609892415392581655986176000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3361480795079182053721721798655 rfl
  have hBridge81 : (rdn ((q11EdgeS002G014082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082P07AtanValue.lo))) = N3.frac (-789311311795) 1099511627776 := root129_rdn_cert (-789311311795 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5397012365519240727069982720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-789311311792 : Int)-1) * 5397012365519240727069982720000 < (-3874377316595730349711071548361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2451524122573136609438402084863 rfl
  have hInt84 : (-3874377316595730349711071548361 : Int) * 1099511627776 ≤ (-789311311792 : Int) * 5397012365519240727069982720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2945488242946104117631580635136 rfl
  have hBridge85 : (rup ((q11EdgeS002G014082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082P07AtanValue.hi))) = N3.frac (-789311311792) 1099511627776 := root129_rup_cert (-789311311792 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G014082P07.g.lo = N3.frac (-789311311795) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-789311311795 : Int) * 1099511627776 = (-789311311795 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G014082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082P07AtanValue.lo))) = q11EdgeS002G014082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G014082P07.g.hi = N3.frac (-49331956987) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-789311311792 : Int) * 68719476736 = (-49331956987 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G014082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G014082Y * q11EdgeS002G014082P07AtanValue.hi))) = q11EdgeS002G014082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G014082P07.l.lo = N3.frac (540676094737) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (540676094737 : Int) * 2199023255552 = (540676094737 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P07LogValue.lo) = q11EdgeS002G014082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G014082P07.l.hi = N3.frac (135169023685) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (135169023685 : Int) * 549755813888 = (135169023685 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G014082P07LogValue.hi) = q11EdgeS002G014082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G014082P07.a.lo = N3.frac (792245630505) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (792245630505 : Int) * 549755813888 = (792245630505 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G014082P07AtanValue.lo = q11EdgeS002G014082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G014082P07.a.hi = N3.frac (396122815253) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (396122815253 : Int) * 274877906944 = (396122815253 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G014082P07AtanValue.hi = q11EdgeS002G014082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G014082P07_exact : edge (q11EdgeS002G014082X - pinnedEdge 7) q11EdgeS002G014082Y = q11EdgeS002G014082P07 := by
  rw [q11EdgeS002G014082P07U_exact]
  exact q11EdgeS002G014082P07AtU_exact

end Li2Lean.P0.Q11Data
end
