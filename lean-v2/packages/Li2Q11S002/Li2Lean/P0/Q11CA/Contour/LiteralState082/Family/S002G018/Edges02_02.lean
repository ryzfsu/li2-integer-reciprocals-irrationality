/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G018.Coordinates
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
def q11EdgeS002G018082P02U : Rat := ((148646465800748153821 : Rat) / 78572607196634645000)
def q11EdgeS002G018082P02LogArgument : Rat := ((22279154365355470314334953877739876900041 : Rat) / 6173654601676642407004213614276025000000)
def q11EdgeS002G018082P02AtanArgument : Rat := ((148646465800748153821 : Rat) / 13541882081250000000)
theorem q11EdgeS002G018082P02U_exact : q11EdgeS002G018082X - pinnedEdge 2 = q11EdgeS002G018082P02U := by
  have hBridge1 : q11EdgeS002G018082X = N3.frac (187932769399065476321) (78572607196634645000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187932769399065476321 : Int) * 32 - (16 : Int) * 78572607196634645000) * (78572607196634645000 : Int) = (148646465800748153821 : Int) * 78572607196634645000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G018082X - pinnedEdge 2) = N3.frac (148646465800748153821) (78572607196634645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G018082P02U = N3.frac (148646465800748153821) (78572607196634645000) := rfl
  have hInt9 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (148646465800748153821 : Int) * 78572607196634645000 = (148646465800748153821 : Int) * 78572607196634645000 := rfl
  have hBridge12 : (q11EdgeS002G018082X - pinnedEdge 2) = q11EdgeS002G018082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G018082P02LogArgument_exact : q11EdgeS002G018082P02U ^ 2 + q11EdgeS002G018082Y ^ 2 = q11EdgeS002G018082P02LogArgument := by
  have hBridge1 : q11EdgeS002G018082P02U = N3.frac (148646465800748153821) (78572607196634645000) := rfl
  have hInt2 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148646465800748153821 : Int) * (148646465800748153821 : Int) * (6173654601676642407004213614276025000000 : Int) = (22095771795052990482733391377739876900041 : Int) * 78572607196634645000 * 78572607196634645000 := rfl
  have hBridge6 : (q11EdgeS002G018082P02U * q11EdgeS002G018082P02U) = N3.frac (22095771795052990482733391377739876900041) (6173654601676642407004213614276025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P02U ^ 2) = (q11EdgeS002G018082P02U * q11EdgeS002G018082P02U) := pow_two q11EdgeS002G018082P02U
  have hBridge8 : (q11EdgeS002G018082P02U ^ 2) = N3.frac (22095771795052990482733391377739876900041) (6173654601676642407004213614276025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082Y = N3.frac (2708376416250000) (15714521439326929) := rfl
  have hInt10 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (246946184067065696280168544571041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2708376416250000 : Int) * (2708376416250000 : Int) * (246946184067065696280168544571041 : Int) = (7335302812099193264062500000000 : Int) * 15714521439326929 * 15714521439326929 := rfl
  have hBridge14 : (q11EdgeS002G018082Y * q11EdgeS002G018082Y) = N3.frac (7335302812099193264062500000000) (246946184067065696280168544571041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G018082Y ^ 2) = (q11EdgeS002G018082Y * q11EdgeS002G018082Y) := pow_two q11EdgeS002G018082Y
  have hBridge16 : (q11EdgeS002G018082Y ^ 2) = N3.frac (7335302812099193264062500000000) (246946184067065696280168544571041) := hBridge15.trans hBridge14
  have hInt17 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (246946184067065696280168544571041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((22095771795052990482733391377739876900041 : Int) * 246946184067065696280168544571041 + (7335302812099193264062500000000 : Int) * 6173654601676642407004213614276025000000) * (6173654601676642407004213614276025000000 : Int) = (22279154365355470314334953877739876900041 : Int) * 6173654601676642407004213614276025000000 * 246946184067065696280168544571041 := rfl
  have hBridge21 : ((q11EdgeS002G018082P02U ^ 2) + (q11EdgeS002G018082Y ^ 2)) = N3.frac (22279154365355470314334953877739876900041) (6173654601676642407004213614276025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G018082P02LogArgument = N3.frac (22279154365355470314334953877739876900041) (6173654601676642407004213614276025000000) := rfl
  have hInt23 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22279154365355470314334953877739876900041 : Int) * 6173654601676642407004213614276025000000 = (22279154365355470314334953877739876900041 : Int) * 6173654601676642407004213614276025000000 := rfl
  have hBridge26 : ((q11EdgeS002G018082P02U ^ 2) + (q11EdgeS002G018082Y ^ 2)) = q11EdgeS002G018082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G018082P02AtanArgument_exact : q11EdgeS002G018082P02U / q11EdgeS002G018082Y = q11EdgeS002G018082P02AtanArgument := by
  have hBridge1 : q11EdgeS002G018082P02U = N3.frac (148646465800748153821) (78572607196634645000) := rfl
  have hBridge2 : q11EdgeS002G018082Y = N3.frac (2708376416250000) (15714521439326929) := rfl
  have hInt3 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13541882081250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2708376416250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (148646465800748153821 : Int) * 15714521439326929 * (13541882081250000000 : Int) = (148646465800748153821 : Int) * 78572607196634645000 * (2708376416250000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G018082P02U / q11EdgeS002G018082Y) = N3.frac (148646465800748153821) (13541882081250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G018082P02AtanArgument = N3.frac (148646465800748153821) (13541882081250000000) := rfl
  have hInt10 : (13541882081250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (13541882081250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (148646465800748153821 : Int) * 13541882081250000000 = (148646465800748153821 : Int) * 13541882081250000000 := rfl
  have hBridge13 : (q11EdgeS002G018082P02U / q11EdgeS002G018082Y) = q11EdgeS002G018082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G018082P02LogK : Int := 2
def q11EdgeS002G018082P02LogDown : Rat := ((991964681465 : Rat) / 1099511627776)
def q11EdgeS002G018082P02LogUp : Rat := ((495982340733 : Rat) / 549755813888)
def q11EdgeS002G018082P02LogY : Rat := ((-107546946311 : Rat) / 2091476309241)
theorem q11EdgeS002G018082P02LogK_exact : logRed q11EdgeS002G018082P02LogArgument = q11EdgeS002G018082P02LogK := by
  have hBridge1 : q11EdgeS002G018082P02LogArgument = N3.frac (22279154365355470314334953877739876900041) (6173654601676642407004213614276025000000) := rfl
  have hInt2 : (6173654601676642407004213614276025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1988696442842529775738565839982611197561 : Int) * 22279154365355470314334953877739876900041 + (-7176701304910916308830471247632805635812 : Int) * 6173654601676642407004213614276025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G018082P02LogArgument.num = (22279154365355470314334953877739876900041 : Int) ∧ q11EdgeS002G018082P02LogArgument.den = (6173654601676642407004213614276025000000 : Nat) := N3.canonical hInt2 (1988696442842529775738565839982611197561) (-7176701304910916308830471247632805635812) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 22279154365355470314334953877739876900041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (22279154365355470314334953877739876900041 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 22279154365355470314334953877739876900041 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6173654601676642407004213614276025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6173654601676642407004213614276025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6173654601676642407004213614276025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24694618406706569628016854457104100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22279154365355470314334953877739876900041 : Int) * 1 * (24694618406706569628016854457104100000000 : Int) = (22279154365355470314334953877739876900041 : Int) * 6173654601676642407004213614276025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G018082P02LogArgument / pow2z (2 : Int)) = N3.frac (22279154365355470314334953877739876900041) (24694618406706569628016854457104100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (24694618406706569628016854457104100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24694618406706569628016854457104099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (22279154365355470314334953877739876900041 : Int) * 3 ≤ (4 : Int) * 24694618406706569628016854457104100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31941010530759867569062556195196769299877 rfl
  have hBridge42 : (q11EdgeS002G018082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (24694618406706569628016854457104100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24694618406706569628016854457104099999999 rfl
  have hInt45 : (2 : Int) * 24694618406706569628016854457104100000000 ≤ (22279154365355470314334953877739876900041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17448226282653271686971152719011430700123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G018082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G018082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G018082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 22279154365355470314334953877739876900041 : Int) - (Nat.log2 6173654601676642407004213614276025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G018082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G018082P02LogDown_exact : rdn (q11EdgeS002G018082P02LogArgument / pow2z q11EdgeS002G018082P02LogK) = q11EdgeS002G018082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G018082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G018082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G018082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P02LogArgument = N3.frac (22279154365355470314334953877739876900041) (6173654601676642407004213614276025000000) := rfl
  have hInt10 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24694618406706569628016854457104100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22279154365355470314334953877739876900041 : Int) * 1 * (24694618406706569628016854457104100000000 : Int) = (22279154365355470314334953877739876900041 : Int) * 6173654601676642407004213614276025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P02LogArgument / pow2z q11EdgeS002G018082P02LogK) = N3.frac (22279154365355470314334953877739876900041) (24694618406706569628016854457104100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24694618406706569628016854457104100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (991964681465 : Int) * 24694618406706569628016854457104100000000 ≤ (22279154365355470314334953877739876900041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16361225401888953815121279424434251138816 rfl
  have hInt18 : (22279154365355470314334953877739876900041 : Int) * 1099511627776 < ((991964681465 : Int)+1) * 24694618406706569628016854457104100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8333393004817615812895575032669848861183 rfl
  have hBridge19 : (rdn (q11EdgeS002G018082P02LogArgument / pow2z q11EdgeS002G018082P02LogK)) = N3.frac (991964681465) 1099511627776 := root129_rdn_cert (991964681465 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G018082P02LogDown = N3.frac (991964681465) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (991964681465 : Int) * 1099511627776 = (991964681465 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G018082P02LogArgument / pow2z q11EdgeS002G018082P02LogK)) = q11EdgeS002G018082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G018082P02LogUp_exact : rup (q11EdgeS002G018082P02LogArgument / pow2z q11EdgeS002G018082P02LogK) = q11EdgeS002G018082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G018082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G018082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G018082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P02LogArgument = N3.frac (22279154365355470314334953877739876900041) (6173654601676642407004213614276025000000) := rfl
  have hInt10 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24694618406706569628016854457104100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22279154365355470314334953877739876900041 : Int) * 1 * (24694618406706569628016854457104100000000 : Int) = (22279154365355470314334953877739876900041 : Int) * 6173654601676642407004213614276025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P02LogArgument / pow2z q11EdgeS002G018082P02LogK) = N3.frac (22279154365355470314334953877739876900041) (24694618406706569628016854457104100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24694618406706569628016854457104100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((991964681466 : Int)-1) * 24694618406706569628016854457104100000000 < (22279154365355470314334953877739876900041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16361225401888953815121279424434251138815 rfl
  have hInt18 : (22279154365355470314334953877739876900041 : Int) * 1099511627776 ≤ (991964681466 : Int) * 24694618406706569628016854457104100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8333393004817615812895575032669848861184 rfl
  have hBridge19 : (rup (q11EdgeS002G018082P02LogArgument / pow2z q11EdgeS002G018082P02LogK)) = N3.frac (991964681466) 1099511627776 := root129_rup_cert (991964681466 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G018082P02LogUp = N3.frac (495982340733) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (991964681466 : Int) * 549755813888 = (495982340733 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G018082P02LogArgument / pow2z q11EdgeS002G018082P02LogK)) = q11EdgeS002G018082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G018082P02LogY_exact : logCoordinate q11EdgeS002G018082P02LogDown = q11EdgeS002G018082P02LogY := by
  have hBridge1 : q11EdgeS002G018082P02LogDown = N3.frac (991964681465) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((991964681465 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-107546946311 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G018082P02LogDown - (1 : Rat)) = N3.frac (-107546946311) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((991964681465 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2091476309241 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G018082P02LogDown + (1 : Rat)) = N3.frac (2091476309241) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2091476309241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2091476309241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-107546946311 : Int) * 1099511627776 * (2091476309241 : Int) = (-107546946311 : Int) * 1099511627776 * (2091476309241 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G018082P02LogDown - (1 : Rat)) / (q11EdgeS002G018082P02LogDown + (1 : Rat))) = N3.frac (-107546946311) (2091476309241) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G018082P02LogDown = ((q11EdgeS002G018082P02LogDown - (1 : Rat)) / (q11EdgeS002G018082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G018082P02LogDown = N3.frac (-107546946311) (2091476309241) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G018082P02LogY = N3.frac (-107546946311) (2091476309241) := rfl
  have hInt23 : (2091476309241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2091476309241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-107546946311 : Int) * 2091476309241 = (-107546946311 : Int) * 2091476309241 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G018082P02LogDown = q11EdgeS002G018082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G018082P02LogH0 : Rat := ((1088404651563939951950739078393469594228581115022127427495326290544218383921600792727627521883044205432393012776746113847316 : Rat) / 1087444663250913029728021855685577386167290170604445766440416000253409271427046408539106345724563759891460181653848632469655)
def q11EdgeS002G018082P02LogH1 : Rat := ((82998411181736276857757803548109844861521030792915103350965797334074881098093222026837356102288141 : Rat) / 248600081758677321804973589036027805135748945245471486383361447738062539987034347747271853975549255)
def q11EdgeS002G018082P02LogH2 : Rat := ((11387975600914103639753348737204036477906974915893488737936879535315839136 : Rat) / 56832317761957768555099143814905207441418182120445921787458733646216900855)
def q11EdgeS002G018082P02LogH3 : Rat := ((2603836061512953906551034910306320691155426968231 : Rat) / 18189363603927140270030992250030600749171019390237)
def q11EdgeS002G018082P02LogH4 : Rat := ((595322244249719700376980 : Rat) / 5346333852586656186884099)
def q11EdgeS002G018082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G018082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G018082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G018082P02LogP1 : Rat := ((11566345660821116508721 : Rat) / 4374273152116355061996081)
def q11EdgeS002G018082P02LogP2 : Rat := ((133780351945595470334673213322614164069055841 : Rat) / 19134265609325952751591043795486735853024059358561)
def q11EdgeS002G018082P02LogP3 : Rat := ((1547349793229059979946140260766871310790555373485327075312712489361 : Rat) / 83698504340337804599327829981951305504634050031929448450621044097155799441)
def q11EdgeS002G018082P02LogP4 : Rat := ((17897182566687389744916133414646247221881121213916329653960583225749946831832557176217281 : Rat) / 366120120408233873930961103853059131199921173906967098128223223032419377071814221227800366763990721)
def q11EdgeS002G018082P02LogP5 : Rat := ((207004999921128023017939922010036756218472738154610742785488279609092333932074000071348327566347608148027407601 : Rat) / 1601509413151344643781268551100577605082736433072001946939521745827748199738013801666683890976175719112877722072031622364401)
def q11EdgeS002G018082P02LogP6 : Rat := ((2394291382606014674160957041706094866438618572769894494886539855262272287890397397410109503796485663188679073958874599152353538188321 : Rat) / 7005439628809546315045938789601593966648851801902553148554710933413546554086407103815034231622989951129956709270143575510508694955322173019815912481)
theorem q11EdgeS002G018082P02LogH6_exact : hsum (q11EdgeS002G018082P02LogY ^ 2) 6 0 = q11EdgeS002G018082P02LogH6 := by
  have hBridge1 : q11EdgeS002G018082P02LogY = N3.frac (-107546946311) (2091476309241) := rfl
  have hInt2 : (2091476309241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2091476309241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4374273152116355061996081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-107546946311 : Int) * (-107546946311 : Int) * (4374273152116355061996081 : Int) = (11566345660821116508721 : Int) * 2091476309241 * 2091476309241 := rfl
  have hBridge6 : (q11EdgeS002G018082P02LogY * q11EdgeS002G018082P02LogY) = N3.frac (11566345660821116508721) (4374273152116355061996081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P02LogY ^ 2) = (q11EdgeS002G018082P02LogY * q11EdgeS002G018082P02LogY) := pow_two q11EdgeS002G018082P02LogY
  have hBridge8 : (q11EdgeS002G018082P02LogY ^ 2) = N3.frac (11566345660821116508721) (4374273152116355061996081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G018082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G018082P02LogH5_exact : hsum (q11EdgeS002G018082P02LogY ^ 2) 5 1 = q11EdgeS002G018082P02LogH5 := by
  have hBridge1 : q11EdgeS002G018082P02LogY = N3.frac (-107546946311) (2091476309241) := rfl
  have hInt2 : (2091476309241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2091476309241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4374273152116355061996081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-107546946311 : Int) * (-107546946311 : Int) * (4374273152116355061996081 : Int) = (11566345660821116508721 : Int) * 2091476309241 * 2091476309241 := rfl
  have hBridge6 : (q11EdgeS002G018082P02LogY * q11EdgeS002G018082P02LogY) = N3.frac (11566345660821116508721) (4374273152116355061996081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P02LogY ^ 2) = (q11EdgeS002G018082P02LogY * q11EdgeS002G018082P02LogY) := pow_two q11EdgeS002G018082P02LogY
  have hBridge8 : (q11EdgeS002G018082P02LogY ^ 2) = N3.frac (11566345660821116508721) (4374273152116355061996081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4374273152116355061996081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11566345660821116508721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4374273152116355061996081 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G018082P02LogY ^ 2) * q11EdgeS002G018082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G018082P02LogY ^ 2) * q11EdgeS002G018082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G018082P02LogY ^ 2) * q11EdgeS002G018082P02LogH6)) = q11EdgeS002G018082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082P02LogY ^ 2) 5 0 q11EdgeS002G018082P02LogH6 q11EdgeS002G018082P02LogH5 q11EdgeS002G018082P02LogH6_exact hBridge32
theorem q11EdgeS002G018082P02LogH4_exact : hsum (q11EdgeS002G018082P02LogY ^ 2) 4 2 = q11EdgeS002G018082P02LogH4 := by
  have hBridge1 : q11EdgeS002G018082P02LogY = N3.frac (-107546946311) (2091476309241) := rfl
  have hInt2 : (2091476309241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2091476309241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4374273152116355061996081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-107546946311 : Int) * (-107546946311 : Int) * (4374273152116355061996081 : Int) = (11566345660821116508721 : Int) * 2091476309241 * 2091476309241 := rfl
  have hBridge6 : (q11EdgeS002G018082P02LogY * q11EdgeS002G018082P02LogY) = N3.frac (11566345660821116508721) (4374273152116355061996081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P02LogY ^ 2) = (q11EdgeS002G018082P02LogY * q11EdgeS002G018082P02LogY) := pow_two q11EdgeS002G018082P02LogY
  have hBridge8 : (q11EdgeS002G018082P02LogY ^ 2) = N3.frac (11566345660821116508721) (4374273152116355061996081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P02LogH4 = N3.frac (595322244249719700376980) (5346333852586656186884099) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4374273152116355061996081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48117004673279905681956891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11566345660821116508721 : Int) * (1 : Int) * (48117004673279905681956891 : Int) = (11566345660821116508721 : Int) * 4374273152116355061996081 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G018082P02LogY ^ 2) * q11EdgeS002G018082P02LogH5) = N3.frac (11566345660821116508721) (48117004673279905681956891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48117004673279905681956891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5346333852586656186884099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48117004673279905681956891 + (11566345660821116508721 : Int) * 9) * (5346333852586656186884099 : Int) = (595322244249719700376980 : Int) * 9 * 48117004673279905681956891 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G018082P02LogY ^ 2) * q11EdgeS002G018082P02LogH5)) = N3.frac (595322244249719700376980) (5346333852586656186884099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5346333852586656186884099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5346333852586656186884099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (595322244249719700376980 : Int) * 5346333852586656186884099 = (595322244249719700376980 : Int) * 5346333852586656186884099 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G018082P02LogY ^ 2) * q11EdgeS002G018082P02LogH5)) = q11EdgeS002G018082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082P02LogY ^ 2) 4 1 q11EdgeS002G018082P02LogH5 q11EdgeS002G018082P02LogH4 q11EdgeS002G018082P02LogH5_exact hBridge32
theorem q11EdgeS002G018082P02LogH3_exact : hsum (q11EdgeS002G018082P02LogY ^ 2) 3 3 = q11EdgeS002G018082P02LogH3 := by
  have hBridge1 : q11EdgeS002G018082P02LogY = N3.frac (-107546946311) (2091476309241) := rfl
  have hInt2 : (2091476309241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2091476309241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4374273152116355061996081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-107546946311 : Int) * (-107546946311 : Int) * (4374273152116355061996081 : Int) = (11566345660821116508721 : Int) * 2091476309241 * 2091476309241 := rfl
  have hBridge6 : (q11EdgeS002G018082P02LogY * q11EdgeS002G018082P02LogY) = N3.frac (11566345660821116508721) (4374273152116355061996081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P02LogY ^ 2) = (q11EdgeS002G018082P02LogY * q11EdgeS002G018082P02LogY) := pow_two q11EdgeS002G018082P02LogY
  have hBridge8 : (q11EdgeS002G018082P02LogY ^ 2) = N3.frac (11566345660821116508721) (4374273152116355061996081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P02LogH3 = N3.frac (2603836061512953906551034910306320691155426968231) (18189363603927140270030992250030600749171019390237) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082P02LogH4 = N3.frac (595322244249719700376980) (5346333852586656186884099) := rfl
  have hInt19 : (4374273152116355061996081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5346333852586656186884099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2598480514846734324290141750004371535595859912891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11566345660821116508721 : Int) * (595322244249719700376980 : Int) * (2598480514846734324290141750004371535595859912891 : Int) = (765078095174226037270451471707022222795293620 : Int) * 4374273152116355061996081 * 5346333852586656186884099 := rfl
  have hBridge23 : ((q11EdgeS002G018082P02LogY ^ 2) * q11EdgeS002G018082P02LogH4) = N3.frac (765078095174226037270451471707022222795293620) (2598480514846734324290141750004371535595859912891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2598480514846734324290141750004371535595859912891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18189363603927140270030992250030600749171019390237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2598480514846734324290141750004371535595859912891 + (765078095174226037270451471707022222795293620 : Int) * 7) * (18189363603927140270030992250030600749171019390237 : Int) = (2603836061512953906551034910306320691155426968231 : Int) * 7 * 2598480514846734324290141750004371535595859912891 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G018082P02LogY ^ 2) * q11EdgeS002G018082P02LogH4)) = N3.frac (2603836061512953906551034910306320691155426968231) (18189363603927140270030992250030600749171019390237) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18189363603927140270030992250030600749171019390237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18189363603927140270030992250030600749171019390237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2603836061512953906551034910306320691155426968231 : Int) * 18189363603927140270030992250030600749171019390237 = (2603836061512953906551034910306320691155426968231 : Int) * 18189363603927140270030992250030600749171019390237 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G018082P02LogY ^ 2) * q11EdgeS002G018082P02LogH4)) = q11EdgeS002G018082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082P02LogY ^ 2) 3 2 q11EdgeS002G018082P02LogH4 q11EdgeS002G018082P02LogH3 q11EdgeS002G018082P02LogH4_exact hBridge32
theorem q11EdgeS002G018082P02LogH2_exact : hsum (q11EdgeS002G018082P02LogY ^ 2) 2 4 = q11EdgeS002G018082P02LogH2 := by
  have hBridge1 : q11EdgeS002G018082P02LogY = N3.frac (-107546946311) (2091476309241) := rfl
  have hInt2 : (2091476309241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2091476309241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4374273152116355061996081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-107546946311 : Int) * (-107546946311 : Int) * (4374273152116355061996081 : Int) = (11566345660821116508721 : Int) * 2091476309241 * 2091476309241 := rfl
  have hBridge6 : (q11EdgeS002G018082P02LogY * q11EdgeS002G018082P02LogY) = N3.frac (11566345660821116508721) (4374273152116355061996081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P02LogY ^ 2) = (q11EdgeS002G018082P02LogY * q11EdgeS002G018082P02LogY) := pow_two q11EdgeS002G018082P02LogY
  have hBridge8 : (q11EdgeS002G018082P02LogY ^ 2) = N3.frac (11566345660821116508721) (4374273152116355061996081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P02LogH2 = N3.frac (11387975600914103639753348737204036477906974915893488737936879535315839136) (56832317761957768555099143814905207441418182120445921787458733646216900855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082P02LogH3 = N3.frac (2603836061512953906551034910306320691155426968231) (18189363603927140270030992250030600749171019390237) := rfl
  have hInt19 : (4374273152116355061996081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18189363603927140270030992250030600749171019390237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11366463552391553711019828762981041488283636424089184357491746729243380171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11566345660821116508721 : Int) * (2603836061512953906551034910306320691155426968231 : Int) * (11366463552391553711019828762981041488283636424089184357491746729243380171 : Int) = (4302409704509985746703994844598997924667698360860876089026561214491793 : Int) * 4374273152116355061996081 * 18189363603927140270030992250030600749171019390237 := rfl
  have hBridge23 : ((q11EdgeS002G018082P02LogY ^ 2) * q11EdgeS002G018082P02LogH3) = N3.frac (4302409704509985746703994844598997924667698360860876089026561214491793) (11366463552391553711019828762981041488283636424089184357491746729243380171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11366463552391553711019828762981041488283636424089184357491746729243380171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (56832317761957768555099143814905207441418182120445921787458733646216900855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11366463552391553711019828762981041488283636424089184357491746729243380171 + (4302409704509985746703994844598997924667698360860876089026561214491793 : Int) * 5) * (56832317761957768555099143814905207441418182120445921787458733646216900855 : Int) = (11387975600914103639753348737204036477906974915893488737936879535315839136 : Int) * 5 * 11366463552391553711019828762981041488283636424089184357491746729243380171 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G018082P02LogY ^ 2) * q11EdgeS002G018082P02LogH3)) = N3.frac (11387975600914103639753348737204036477906974915893488737936879535315839136) (56832317761957768555099143814905207441418182120445921787458733646216900855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (56832317761957768555099143814905207441418182120445921787458733646216900855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56832317761957768555099143814905207441418182120445921787458733646216900855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11387975600914103639753348737204036477906974915893488737936879535315839136 : Int) * 56832317761957768555099143814905207441418182120445921787458733646216900855 = (11387975600914103639753348737204036477906974915893488737936879535315839136 : Int) * 56832317761957768555099143814905207441418182120445921787458733646216900855 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G018082P02LogY ^ 2) * q11EdgeS002G018082P02LogH3)) = q11EdgeS002G018082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082P02LogY ^ 2) 2 3 q11EdgeS002G018082P02LogH3 q11EdgeS002G018082P02LogH2 q11EdgeS002G018082P02LogH3_exact hBridge32
theorem q11EdgeS002G018082P02LogH1_exact : hsum (q11EdgeS002G018082P02LogY ^ 2) 1 5 = q11EdgeS002G018082P02LogH1 := by
  have hBridge1 : q11EdgeS002G018082P02LogY = N3.frac (-107546946311) (2091476309241) := rfl
  have hInt2 : (2091476309241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2091476309241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4374273152116355061996081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-107546946311 : Int) * (-107546946311 : Int) * (4374273152116355061996081 : Int) = (11566345660821116508721 : Int) * 2091476309241 * 2091476309241 := rfl
  have hBridge6 : (q11EdgeS002G018082P02LogY * q11EdgeS002G018082P02LogY) = N3.frac (11566345660821116508721) (4374273152116355061996081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P02LogY ^ 2) = (q11EdgeS002G018082P02LogY * q11EdgeS002G018082P02LogY) := pow_two q11EdgeS002G018082P02LogY
  have hBridge8 : (q11EdgeS002G018082P02LogY ^ 2) = N3.frac (11566345660821116508721) (4374273152116355061996081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P02LogH1 = N3.frac (82998411181736276857757803548109844861521030792915103350965797334074881098093222026837356102288141) (248600081758677321804973589036027805135748945245471486383361447738062539987034347747271853975549255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082P02LogH2 = N3.frac (11387975600914103639753348737204036477906974915893488737936879535315839136) (56832317761957768555099143814905207441418182120445921787458733646216900855) := rfl
  have hInt19 : (4374273152116355061996081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (56832317761957768555099143814905207441418182120445921787458733646216900855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (248600081758677321804973589036027805135748945245471486383361447738062539987034347747271853975549255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11566345660821116508721 : Int) * (11387975600914103639753348737204036477906974915893488737936879535315839136 : Int) * (248600081758677321804973589036027805135748945245471486383361447738062539987034347747271853975549255 : Int) = (131717262177169589433273869433909816271382377757941223178648088054034435748439444413404777105056 : Int) * 4374273152116355061996081 * 56832317761957768555099143814905207441418182120445921787458733646216900855 := rfl
  have hBridge23 : ((q11EdgeS002G018082P02LogY ^ 2) * q11EdgeS002G018082P02LogH2) = N3.frac (131717262177169589433273869433909816271382377757941223178648088054034435748439444413404777105056) (248600081758677321804973589036027805135748945245471486383361447738062539987034347747271853975549255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (248600081758677321804973589036027805135748945245471486383361447738062539987034347747271853975549255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (248600081758677321804973589036027805135748945245471486383361447738062539987034347747271853975549255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 248600081758677321804973589036027805135748945245471486383361447738062539987034347747271853975549255 + (131717262177169589433273869433909816271382377757941223178648088054034435748439444413404777105056 : Int) * 3) * (248600081758677321804973589036027805135748945245471486383361447738062539987034347747271853975549255 : Int) = (82998411181736276857757803548109844861521030792915103350965797334074881098093222026837356102288141 : Int) * 3 * 248600081758677321804973589036027805135748945245471486383361447738062539987034347747271853975549255 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G018082P02LogY ^ 2) * q11EdgeS002G018082P02LogH2)) = N3.frac (82998411181736276857757803548109844861521030792915103350965797334074881098093222026837356102288141) (248600081758677321804973589036027805135748945245471486383361447738062539987034347747271853975549255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (248600081758677321804973589036027805135748945245471486383361447738062539987034347747271853975549255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (248600081758677321804973589036027805135748945245471486383361447738062539987034347747271853975549255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (82998411181736276857757803548109844861521030792915103350965797334074881098093222026837356102288141 : Int) * 248600081758677321804973589036027805135748945245471486383361447738062539987034347747271853975549255 = (82998411181736276857757803548109844861521030792915103350965797334074881098093222026837356102288141 : Int) * 248600081758677321804973589036027805135748945245471486383361447738062539987034347747271853975549255 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G018082P02LogY ^ 2) * q11EdgeS002G018082P02LogH2)) = q11EdgeS002G018082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082P02LogY ^ 2) 1 4 q11EdgeS002G018082P02LogH2 q11EdgeS002G018082P02LogH1 q11EdgeS002G018082P02LogH2_exact hBridge32
theorem q11EdgeS002G018082P02LogH0_exact : hsum (q11EdgeS002G018082P02LogY ^ 2) 0 6 = q11EdgeS002G018082P02LogH0 := by
  have hBridge1 : q11EdgeS002G018082P02LogY = N3.frac (-107546946311) (2091476309241) := rfl
  have hInt2 : (2091476309241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2091476309241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4374273152116355061996081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-107546946311 : Int) * (-107546946311 : Int) * (4374273152116355061996081 : Int) = (11566345660821116508721 : Int) * 2091476309241 * 2091476309241 := rfl
  have hBridge6 : (q11EdgeS002G018082P02LogY * q11EdgeS002G018082P02LogY) = N3.frac (11566345660821116508721) (4374273152116355061996081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P02LogY ^ 2) = (q11EdgeS002G018082P02LogY * q11EdgeS002G018082P02LogY) := pow_two q11EdgeS002G018082P02LogY
  have hBridge8 : (q11EdgeS002G018082P02LogY ^ 2) = N3.frac (11566345660821116508721) (4374273152116355061996081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P02LogH0 = N3.frac (1088404651563939951950739078393469594228581115022127427495326290544218383921600792727627521883044205432393012776746113847316) (1087444663250913029728021855685577386167290170604445766440416000253409271427046408539106345724563759891460181653848632469655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082P02LogH1 = N3.frac (82998411181736276857757803548109844861521030792915103350965797334074881098093222026837356102288141) (248600081758677321804973589036027805135748945245471486383361447738062539987034347747271853975549255) := rfl
  have hInt19 : (4374273152116355061996081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (248600081758677321804973589036027805135748945245471486383361447738062539987034347747271853975549255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1087444663250913029728021855685577386167290170604445766440416000253409271427046408539106345724563759891460181653848632469655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11566345660821116508721 : Int) * (82998411181736276857757803548109844861521030792915103350965797334074881098093222026837356102288141 : Int) * (1087444663250913029728021855685577386167290170604445766440416000253409271427046408539106345724563759891460181653848632469655 : Int) = (959988313026922222717222707892208061290944417681661054910290290809112494554384188521176158480445540932831122897481377661 : Int) * 4374273152116355061996081 * 248600081758677321804973589036027805135748945245471486383361447738062539987034347747271853975549255 := rfl
  have hBridge23 : ((q11EdgeS002G018082P02LogY ^ 2) * q11EdgeS002G018082P02LogH1) = N3.frac (959988313026922222717222707892208061290944417681661054910290290809112494554384188521176158480445540932831122897481377661) (1087444663250913029728021855685577386167290170604445766440416000253409271427046408539106345724563759891460181653848632469655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1087444663250913029728021855685577386167290170604445766440416000253409271427046408539106345724563759891460181653848632469655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1087444663250913029728021855685577386167290170604445766440416000253409271427046408539106345724563759891460181653848632469655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1087444663250913029728021855685577386167290170604445766440416000253409271427046408539106345724563759891460181653848632469655 + (959988313026922222717222707892208061290944417681661054910290290809112494554384188521176158480445540932831122897481377661 : Int) * 1) * (1087444663250913029728021855685577386167290170604445766440416000253409271427046408539106345724563759891460181653848632469655 : Int) = (1088404651563939951950739078393469594228581115022127427495326290544218383921600792727627521883044205432393012776746113847316 : Int) * 1 * 1087444663250913029728021855685577386167290170604445766440416000253409271427046408539106345724563759891460181653848632469655 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G018082P02LogY ^ 2) * q11EdgeS002G018082P02LogH1)) = N3.frac (1088404651563939951950739078393469594228581115022127427495326290544218383921600792727627521883044205432393012776746113847316) (1087444663250913029728021855685577386167290170604445766440416000253409271427046408539106345724563759891460181653848632469655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1087444663250913029728021855685577386167290170604445766440416000253409271427046408539106345724563759891460181653848632469655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1087444663250913029728021855685577386167290170604445766440416000253409271427046408539106345724563759891460181653848632469655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1088404651563939951950739078393469594228581115022127427495326290544218383921600792727627521883044205432393012776746113847316 : Int) * 1087444663250913029728021855685577386167290170604445766440416000253409271427046408539106345724563759891460181653848632469655 = (1088404651563939951950739078393469594228581115022127427495326290544218383921600792727627521883044205432393012776746113847316 : Int) * 1087444663250913029728021855685577386167290170604445766440416000253409271427046408539106345724563759891460181653848632469655 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G018082P02LogY ^ 2) * q11EdgeS002G018082P02LogH1)) = q11EdgeS002G018082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082P02LogY ^ 2) 0 5 q11EdgeS002G018082P02LogH1 q11EdgeS002G018082P02LogH0 q11EdgeS002G018082P02LogH1_exact hBridge32
theorem q11EdgeS002G018082P02LogP0_exact : (q11EdgeS002G018082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G018082P02LogP0 := by
  have hBridge1 : q11EdgeS002G018082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G018082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G018082P02LogP1_exact : (q11EdgeS002G018082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G018082P02LogP1 := by
  have hBridge1 : q11EdgeS002G018082P02LogP1 = N3.frac (11566345660821116508721) (4374273152116355061996081) := rfl
  have hBridge2 : q11EdgeS002G018082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G018082P02LogY = N3.frac (-107546946311) (2091476309241) := rfl
  have hInt4 : (2091476309241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2091476309241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4374273152116355061996081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-107546946311 : Int) * (-107546946311 : Int) * (4374273152116355061996081 : Int) = (11566345660821116508721 : Int) * 2091476309241 * 2091476309241 := rfl
  have hBridge8 : (q11EdgeS002G018082P02LogY * q11EdgeS002G018082P02LogY) = N3.frac (11566345660821116508721) (4374273152116355061996081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P02LogY ^ 2) = (q11EdgeS002G018082P02LogY * q11EdgeS002G018082P02LogY) := pow_two q11EdgeS002G018082P02LogY
  have hBridge10 : (q11EdgeS002G018082P02LogY ^ 2) = N3.frac (11566345660821116508721) (4374273152116355061996081) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4374273152116355061996081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4374273152116355061996081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (11566345660821116508721 : Int) * (4374273152116355061996081 : Int) = (11566345660821116508721 : Int) * 1 * 4374273152116355061996081 := rfl
  have hBridge15 : (q11EdgeS002G018082P02LogP0 * (q11EdgeS002G018082P02LogY ^ 2)) = N3.frac (11566345660821116508721) (4374273152116355061996081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4374273152116355061996081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4374273152116355061996081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11566345660821116508721 : Int) * 4374273152116355061996081 = (11566345660821116508721 : Int) * 4374273152116355061996081 := rfl
  have hBridge19 : (q11EdgeS002G018082P02LogP0 * (q11EdgeS002G018082P02LogY ^ 2)) = q11EdgeS002G018082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P02LogY ^ 2) 0 q11EdgeS002G018082P02LogP0 q11EdgeS002G018082P02LogP1 q11EdgeS002G018082P02LogP0_exact hBridge19
theorem q11EdgeS002G018082P02LogP2_exact : (q11EdgeS002G018082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G018082P02LogP2 := by
  have hBridge1 : q11EdgeS002G018082P02LogP2 = N3.frac (133780351945595470334673213322614164069055841) (19134265609325952751591043795486735853024059358561) := rfl
  have hBridge2 : q11EdgeS002G018082P02LogP1 = N3.frac (11566345660821116508721) (4374273152116355061996081) := rfl
  have hBridge3 : q11EdgeS002G018082P02LogY = N3.frac (-107546946311) (2091476309241) := rfl
  have hInt4 : (2091476309241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2091476309241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4374273152116355061996081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-107546946311 : Int) * (-107546946311 : Int) * (4374273152116355061996081 : Int) = (11566345660821116508721 : Int) * 2091476309241 * 2091476309241 := rfl
  have hBridge8 : (q11EdgeS002G018082P02LogY * q11EdgeS002G018082P02LogY) = N3.frac (11566345660821116508721) (4374273152116355061996081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P02LogY ^ 2) = (q11EdgeS002G018082P02LogY * q11EdgeS002G018082P02LogY) := pow_two q11EdgeS002G018082P02LogY
  have hBridge10 : (q11EdgeS002G018082P02LogY ^ 2) = N3.frac (11566345660821116508721) (4374273152116355061996081) := hBridge9.trans hBridge8
  have hInt11 : (4374273152116355061996081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4374273152116355061996081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19134265609325952751591043795486735853024059358561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11566345660821116508721 : Int) * (11566345660821116508721 : Int) * (19134265609325952751591043795486735853024059358561 : Int) = (133780351945595470334673213322614164069055841 : Int) * 4374273152116355061996081 * 4374273152116355061996081 := rfl
  have hBridge15 : (q11EdgeS002G018082P02LogP1 * (q11EdgeS002G018082P02LogY ^ 2)) = N3.frac (133780351945595470334673213322614164069055841) (19134265609325952751591043795486735853024059358561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19134265609325952751591043795486735853024059358561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19134265609325952751591043795486735853024059358561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (133780351945595470334673213322614164069055841 : Int) * 19134265609325952751591043795486735853024059358561 = (133780351945595470334673213322614164069055841 : Int) * 19134265609325952751591043795486735853024059358561 := rfl
  have hBridge19 : (q11EdgeS002G018082P02LogP1 * (q11EdgeS002G018082P02LogY ^ 2)) = q11EdgeS002G018082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P02LogY ^ 2) 1 q11EdgeS002G018082P02LogP1 q11EdgeS002G018082P02LogP2 q11EdgeS002G018082P02LogP1_exact hBridge19
theorem q11EdgeS002G018082P02LogP3_exact : (q11EdgeS002G018082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G018082P02LogP3 := by
  have hBridge1 : q11EdgeS002G018082P02LogP3 = N3.frac (1547349793229059979946140260766871310790555373485327075312712489361) (83698504340337804599327829981951305504634050031929448450621044097155799441) := rfl
  have hBridge2 : q11EdgeS002G018082P02LogP2 = N3.frac (133780351945595470334673213322614164069055841) (19134265609325952751591043795486735853024059358561) := rfl
  have hBridge3 : q11EdgeS002G018082P02LogY = N3.frac (-107546946311) (2091476309241) := rfl
  have hInt4 : (2091476309241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2091476309241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4374273152116355061996081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-107546946311 : Int) * (-107546946311 : Int) * (4374273152116355061996081 : Int) = (11566345660821116508721 : Int) * 2091476309241 * 2091476309241 := rfl
  have hBridge8 : (q11EdgeS002G018082P02LogY * q11EdgeS002G018082P02LogY) = N3.frac (11566345660821116508721) (4374273152116355061996081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P02LogY ^ 2) = (q11EdgeS002G018082P02LogY * q11EdgeS002G018082P02LogY) := pow_two q11EdgeS002G018082P02LogY
  have hBridge10 : (q11EdgeS002G018082P02LogY ^ 2) = N3.frac (11566345660821116508721) (4374273152116355061996081) := hBridge9.trans hBridge8
  have hInt11 : (19134265609325952751591043795486735853024059358561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4374273152116355061996081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (83698504340337804599327829981951305504634050031929448450621044097155799441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (133780351945595470334673213322614164069055841 : Int) * (11566345660821116508721 : Int) * (83698504340337804599327829981951305504634050031929448450621044097155799441 : Int) = (1547349793229059979946140260766871310790555373485327075312712489361 : Int) * 19134265609325952751591043795486735853024059358561 * 4374273152116355061996081 := rfl
  have hBridge15 : (q11EdgeS002G018082P02LogP2 * (q11EdgeS002G018082P02LogY ^ 2)) = N3.frac (1547349793229059979946140260766871310790555373485327075312712489361) (83698504340337804599327829981951305504634050031929448450621044097155799441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (83698504340337804599327829981951305504634050031929448450621044097155799441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (83698504340337804599327829981951305504634050031929448450621044097155799441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1547349793229059979946140260766871310790555373485327075312712489361 : Int) * 83698504340337804599327829981951305504634050031929448450621044097155799441 = (1547349793229059979946140260766871310790555373485327075312712489361 : Int) * 83698504340337804599327829981951305504634050031929448450621044097155799441 := rfl
  have hBridge19 : (q11EdgeS002G018082P02LogP2 * (q11EdgeS002G018082P02LogY ^ 2)) = q11EdgeS002G018082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P02LogY ^ 2) 2 q11EdgeS002G018082P02LogP2 q11EdgeS002G018082P02LogP3 q11EdgeS002G018082P02LogP2_exact hBridge19
theorem q11EdgeS002G018082P02LogP4_exact : (q11EdgeS002G018082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G018082P02LogP4 := by
  have hBridge1 : q11EdgeS002G018082P02LogP4 = N3.frac (17897182566687389744916133414646247221881121213916329653960583225749946831832557176217281) (366120120408233873930961103853059131199921173906967098128223223032419377071814221227800366763990721) := rfl
  have hBridge2 : q11EdgeS002G018082P02LogP3 = N3.frac (1547349793229059979946140260766871310790555373485327075312712489361) (83698504340337804599327829981951305504634050031929448450621044097155799441) := rfl
  have hBridge3 : q11EdgeS002G018082P02LogY = N3.frac (-107546946311) (2091476309241) := rfl
  have hInt4 : (2091476309241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2091476309241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4374273152116355061996081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-107546946311 : Int) * (-107546946311 : Int) * (4374273152116355061996081 : Int) = (11566345660821116508721 : Int) * 2091476309241 * 2091476309241 := rfl
  have hBridge8 : (q11EdgeS002G018082P02LogY * q11EdgeS002G018082P02LogY) = N3.frac (11566345660821116508721) (4374273152116355061996081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P02LogY ^ 2) = (q11EdgeS002G018082P02LogY * q11EdgeS002G018082P02LogY) := pow_two q11EdgeS002G018082P02LogY
  have hBridge10 : (q11EdgeS002G018082P02LogY ^ 2) = N3.frac (11566345660821116508721) (4374273152116355061996081) := hBridge9.trans hBridge8
  have hInt11 : (83698504340337804599327829981951305504634050031929448450621044097155799441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4374273152116355061996081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (366120120408233873930961103853059131199921173906967098128223223032419377071814221227800366763990721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1547349793229059979946140260766871310790555373485327075312712489361 : Int) * (11566345660821116508721 : Int) * (366120120408233873930961103853059131199921173906967098128223223032419377071814221227800366763990721 : Int) = (17897182566687389744916133414646247221881121213916329653960583225749946831832557176217281 : Int) * 83698504340337804599327829981951305504634050031929448450621044097155799441 * 4374273152116355061996081 := rfl
  have hBridge15 : (q11EdgeS002G018082P02LogP3 * (q11EdgeS002G018082P02LogY ^ 2)) = N3.frac (17897182566687389744916133414646247221881121213916329653960583225749946831832557176217281) (366120120408233873930961103853059131199921173906967098128223223032419377071814221227800366763990721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (366120120408233873930961103853059131199921173906967098128223223032419377071814221227800366763990721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (366120120408233873930961103853059131199921173906967098128223223032419377071814221227800366763990721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17897182566687389744916133414646247221881121213916329653960583225749946831832557176217281 : Int) * 366120120408233873930961103853059131199921173906967098128223223032419377071814221227800366763990721 = (17897182566687389744916133414646247221881121213916329653960583225749946831832557176217281 : Int) * 366120120408233873930961103853059131199921173906967098128223223032419377071814221227800366763990721 := rfl
  have hBridge19 : (q11EdgeS002G018082P02LogP3 * (q11EdgeS002G018082P02LogY ^ 2)) = q11EdgeS002G018082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P02LogY ^ 2) 3 q11EdgeS002G018082P02LogP3 q11EdgeS002G018082P02LogP4 q11EdgeS002G018082P02LogP3_exact hBridge19
theorem q11EdgeS002G018082P02LogP5_exact : (q11EdgeS002G018082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G018082P02LogP5 := by
  have hBridge1 : q11EdgeS002G018082P02LogP5 = N3.frac (207004999921128023017939922010036756218472738154610742785488279609092333932074000071348327566347608148027407601) (1601509413151344643781268551100577605082736433072001946939521745827748199738013801666683890976175719112877722072031622364401) := rfl
  have hBridge2 : q11EdgeS002G018082P02LogP4 = N3.frac (17897182566687389744916133414646247221881121213916329653960583225749946831832557176217281) (366120120408233873930961103853059131199921173906967098128223223032419377071814221227800366763990721) := rfl
  have hBridge3 : q11EdgeS002G018082P02LogY = N3.frac (-107546946311) (2091476309241) := rfl
  have hInt4 : (2091476309241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2091476309241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4374273152116355061996081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-107546946311 : Int) * (-107546946311 : Int) * (4374273152116355061996081 : Int) = (11566345660821116508721 : Int) * 2091476309241 * 2091476309241 := rfl
  have hBridge8 : (q11EdgeS002G018082P02LogY * q11EdgeS002G018082P02LogY) = N3.frac (11566345660821116508721) (4374273152116355061996081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P02LogY ^ 2) = (q11EdgeS002G018082P02LogY * q11EdgeS002G018082P02LogY) := pow_two q11EdgeS002G018082P02LogY
  have hBridge10 : (q11EdgeS002G018082P02LogY ^ 2) = N3.frac (11566345660821116508721) (4374273152116355061996081) := hBridge9.trans hBridge8
  have hInt11 : (366120120408233873930961103853059131199921173906967098128223223032419377071814221227800366763990721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4374273152116355061996081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1601509413151344643781268551100577605082736433072001946939521745827748199738013801666683890976175719112877722072031622364401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17897182566687389744916133414646247221881121213916329653960583225749946831832557176217281 : Int) * (11566345660821116508721 : Int) * (1601509413151344643781268551100577605082736433072001946939521745827748199738013801666683890976175719112877722072031622364401 : Int) = (207004999921128023017939922010036756218472738154610742785488279609092333932074000071348327566347608148027407601 : Int) * 366120120408233873930961103853059131199921173906967098128223223032419377071814221227800366763990721 * 4374273152116355061996081 := rfl
  have hBridge15 : (q11EdgeS002G018082P02LogP4 * (q11EdgeS002G018082P02LogY ^ 2)) = N3.frac (207004999921128023017939922010036756218472738154610742785488279609092333932074000071348327566347608148027407601) (1601509413151344643781268551100577605082736433072001946939521745827748199738013801666683890976175719112877722072031622364401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1601509413151344643781268551100577605082736433072001946939521745827748199738013801666683890976175719112877722072031622364401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1601509413151344643781268551100577605082736433072001946939521745827748199738013801666683890976175719112877722072031622364401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (207004999921128023017939922010036756218472738154610742785488279609092333932074000071348327566347608148027407601 : Int) * 1601509413151344643781268551100577605082736433072001946939521745827748199738013801666683890976175719112877722072031622364401 = (207004999921128023017939922010036756218472738154610742785488279609092333932074000071348327566347608148027407601 : Int) * 1601509413151344643781268551100577605082736433072001946939521745827748199738013801666683890976175719112877722072031622364401 := rfl
  have hBridge19 : (q11EdgeS002G018082P02LogP4 * (q11EdgeS002G018082P02LogY ^ 2)) = q11EdgeS002G018082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P02LogY ^ 2) 4 q11EdgeS002G018082P02LogP4 q11EdgeS002G018082P02LogP5 q11EdgeS002G018082P02LogP4_exact hBridge19
theorem q11EdgeS002G018082P02LogP6_exact : (q11EdgeS002G018082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G018082P02LogP6 := by
  have hBridge1 : q11EdgeS002G018082P02LogP6 = N3.frac (2394291382606014674160957041706094866438618572769894494886539855262272287890397397410109503796485663188679073958874599152353538188321) (7005439628809546315045938789601593966648851801902553148554710933413546554086407103815034231622989951129956709270143575510508694955322173019815912481) := rfl
  have hBridge2 : q11EdgeS002G018082P02LogP5 = N3.frac (207004999921128023017939922010036756218472738154610742785488279609092333932074000071348327566347608148027407601) (1601509413151344643781268551100577605082736433072001946939521745827748199738013801666683890976175719112877722072031622364401) := rfl
  have hBridge3 : q11EdgeS002G018082P02LogY = N3.frac (-107546946311) (2091476309241) := rfl
  have hInt4 : (2091476309241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2091476309241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4374273152116355061996081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-107546946311 : Int) * (-107546946311 : Int) * (4374273152116355061996081 : Int) = (11566345660821116508721 : Int) * 2091476309241 * 2091476309241 := rfl
  have hBridge8 : (q11EdgeS002G018082P02LogY * q11EdgeS002G018082P02LogY) = N3.frac (11566345660821116508721) (4374273152116355061996081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P02LogY ^ 2) = (q11EdgeS002G018082P02LogY * q11EdgeS002G018082P02LogY) := pow_two q11EdgeS002G018082P02LogY
  have hBridge10 : (q11EdgeS002G018082P02LogY ^ 2) = N3.frac (11566345660821116508721) (4374273152116355061996081) := hBridge9.trans hBridge8
  have hInt11 : (1601509413151344643781268551100577605082736433072001946939521745827748199738013801666683890976175719112877722072031622364401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4374273152116355061996081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7005439628809546315045938789601593966648851801902553148554710933413546554086407103815034231622989951129956709270143575510508694955322173019815912481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (207004999921128023017939922010036756218472738154610742785488279609092333932074000071348327566347608148027407601 : Int) * (11566345660821116508721 : Int) * (7005439628809546315045938789601593966648851801902553148554710933413546554086407103815034231622989951129956709270143575510508694955322173019815912481 : Int) = (2394291382606014674160957041706094866438618572769894494886539855262272287890397397410109503796485663188679073958874599152353538188321 : Int) * 1601509413151344643781268551100577605082736433072001946939521745827748199738013801666683890976175719112877722072031622364401 * 4374273152116355061996081 := rfl
  have hBridge15 : (q11EdgeS002G018082P02LogP5 * (q11EdgeS002G018082P02LogY ^ 2)) = N3.frac (2394291382606014674160957041706094866438618572769894494886539855262272287890397397410109503796485663188679073958874599152353538188321) (7005439628809546315045938789601593966648851801902553148554710933413546554086407103815034231622989951129956709270143575510508694955322173019815912481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7005439628809546315045938789601593966648851801902553148554710933413546554086407103815034231622989951129956709270143575510508694955322173019815912481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7005439628809546315045938789601593966648851801902553148554710933413546554086407103815034231622989951129956709270143575510508694955322173019815912481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2394291382606014674160957041706094866438618572769894494886539855262272287890397397410109503796485663188679073958874599152353538188321 : Int) * 7005439628809546315045938789601593966648851801902553148554710933413546554086407103815034231622989951129956709270143575510508694955322173019815912481 = (2394291382606014674160957041706094866438618572769894494886539855262272287890397397410109503796485663188679073958874599152353538188321 : Int) * 7005439628809546315045938789601593966648851801902553148554710933413546554086407103815034231622989951129956709270143575510508694955322173019815912481 := rfl
  have hBridge19 : (q11EdgeS002G018082P02LogP5 * (q11EdgeS002G018082P02LogY ^ 2)) = q11EdgeS002G018082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P02LogY ^ 2) 5 q11EdgeS002G018082P02LogP5 q11EdgeS002G018082P02LogP6 q11EdgeS002G018082P02LogP5_exact hBridge19
def q11EdgeS002G018082P02LogPositive : QI := ⟨((705534884621 : Rat) / 549755813888), ((352767442311 : Rat) / 274877906944)⟩
theorem q11EdgeS002G018082P02LogPositive_exact : logPos q11EdgeS002G018082P02LogArgument q11EdgeS002G018082P02LogK = q11EdgeS002G018082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G018082P02LogArgument q11EdgeS002G018082P02LogK q11EdgeS002G018082P02LogDown q11EdgeS002G018082P02LogUp q11EdgeS002G018082P02LogY q11EdgeS002G018082P02LogH0 q11EdgeS002G018082P02LogP6 q11EdgeS002G018082P02LogPositive
    q11EdgeS002G018082P02LogDown_exact q11EdgeS002G018082P02LogUp_exact q11EdgeS002G018082P02LogY_exact q11EdgeS002G018082P02LogH0_exact q11EdgeS002G018082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082P02LogDown = N3.frac (991964681465) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G018082P02LogUp = N3.frac (495982340733) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G018082P02LogY = N3.frac (-107546946311) (2091476309241) := rfl
  have hBridge7 : q11EdgeS002G018082P02LogH0 = N3.frac (1088404651563939951950739078393469594228581115022127427495326290544218383921600792727627521883044205432393012776746113847316) (1087444663250913029728021855685577386167290170604445766440416000253409271427046408539106345724563759891460181653848632469655) := rfl
  have hBridge8 : q11EdgeS002G018082P02LogP6 = N3.frac (2394291382606014674160957041706094866438618572769894494886539855262272287890397397410109503796485663188679073958874599152353538188321) (7005439628809546315045938789601593966648851801902553148554710933413546554086407103815034231622989951129956709270143575510508694955322173019815912481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (991964681465 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 991964681464 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G018082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2091476309241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2091476309240 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-107546946311 : Int) * 1 < (0 : Int) * 2091476309241 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107546946310 rfl
  have hBridge16 : q11EdgeS002G018082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G018082P02LogY) = N3.frac (107546946311) (2091476309241) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-107546946311) (2091476309241))
  have hInt18 : (2091476309241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1087444663250913029728021855685577386167290170604445766440416000253409271427046408539106345724563759891460181653848632469655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2274364750799841688139040464765055323375255852614083461701148754346683743731689819716994406572413172492573247479702757260909114328581855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-107546946311 : Int) * (1088404651563939951950739078393469594228581115022127427495326290544218383921600792727627521883044205432393012776746113847316 : Int) * (2274364750799841688139040464765055323375255852614083461701148754346683743731689819716994406572413172492573247479702757260909114328581855 : Int) = (-117054596626389712196074055380752094583512168638993254021840401772585841507075586088653196342361732782877225885352251335215187503451276 : Int) * 2091476309241 * 1087444663250913029728021855685577386167290170604445766440416000253409271427046408539106345724563759891460181653848632469655 := rfl
  have hBridge22 : (q11EdgeS002G018082P02LogY * q11EdgeS002G018082P02LogH0) = N3.frac (-117054596626389712196074055380752094583512168638993254021840401772585841507075586088653196342361732782877225885352251335215187503451276) (2274364750799841688139040464765055323375255852614083461701148754346683743731689819716994406572413172492573247479702757260909114328581855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2274364750799841688139040464765055323375255852614083461701148754346683743731689819716994406572413172492573247479702757260909114328581855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2274364750799841688139040464765055323375255852614083461701148754346683743731689819716994406572413172492573247479702757260909114328581855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-117054596626389712196074055380752094583512168638993254021840401772585841507075586088653196342361732782877225885352251335215187503451276 : Int) * (2274364750799841688139040464765055323375255852614083461701148754346683743731689819716994406572413172492573247479702757260909114328581855 : Int) = (-234109193252779424392148110761504189167024337277986508043680803545171683014151172177306392684723465565754451770704502670430375006902552 : Int) * 1 * 2274364750799841688139040464765055323375255852614083461701148754346683743731689819716994406572413172492573247479702757260909114328581855 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G018082P02LogY * q11EdgeS002G018082P02LogH0)) = N3.frac (-234109193252779424392148110761504189167024337277986508043680803545171683014151172177306392684723465565754451770704502670430375006902552) (2274364750799841688139040464765055323375255852614083461701148754346683743731689819716994406572413172492573247479702757260909114328581855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2091476309241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7005439628809546315045938789601593966648851801902553148554710933413546554086407103815034231622989951129956709270143575510508694955322173019815912481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14651711019473230941499931887041940578177393811693524321074050816379394452492972316093271725482925352354512815856425536142886117735596733817576612193004547536921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (107546946311 : Int) * (2394291382606014674160957041706094866438618572769894494886539855262272287890397397410109503796485663188679073958874599152353538188321 : Int) * (14651711019473230941499931887041940578177393811693524321074050816379394452492972316093271725482925352354512815856425536142886117735596733817576612193004547536921 : Int) = (257498726778019019427666605936742772442346827422691289798697165850453308569611704351719177253431494289434097430064284737019812080830246794233831 : Int) * 2091476309241 * 7005439628809546315045938789601593966648851801902553148554710933413546554086407103815034231622989951129956709270143575510508694955322173019815912481 := rfl
  have hBridge32 : ((-q11EdgeS002G018082P02LogY) * q11EdgeS002G018082P02LogP6) = N3.frac (257498726778019019427666605936742772442346827422691289798697165850453308569611704351719177253431494289434097430064284737019812080830246794233831) (14651711019473230941499931887041940578177393811693524321074050816379394452492972316093271725482925352354512815856425536142886117735596733817576612193004547536921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2091476309241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2091476309241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4374273152116355061996081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-107546946311 : Int) * (-107546946311 : Int) * (4374273152116355061996081 : Int) = (11566345660821116508721 : Int) * 2091476309241 * 2091476309241 := rfl
  have hBridge37 : (q11EdgeS002G018082P02LogY * q11EdgeS002G018082P02LogY) = N3.frac (11566345660821116508721) (4374273152116355061996081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G018082P02LogY ^ 2) = (q11EdgeS002G018082P02LogY * q11EdgeS002G018082P02LogY) := pow_two q11EdgeS002G018082P02LogY
  have hBridge39 : (q11EdgeS002G018082P02LogY ^ 2) = N3.frac (11566345660821116508721) (4374273152116355061996081) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4374273152116355061996081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4374273152116355061996081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4374273152116355061996081 - (11566345660821116508721 : Int) * 1) * (4374273152116355061996081 : Int) = (4362706806455533945487360 : Int) * 1 * 4374273152116355061996081 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G018082P02LogY ^ 2)) = N3.frac (4362706806455533945487360) (4374273152116355061996081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (14651711019473230941499931887041940578177393811693524321074050816379394452492972316093271725482925352354512815856425536142886117735596733817576612193004547536921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4374273152116355061996081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (14612969324960692793146398361118468622765766952120453237771936998675982788644550996235943767894802722223033088260448694014752690294428336039977706989861742837760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4362706806455533945487360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (257498726778019019427666605936742772442346827422691289798697165850453308569611704351719177253431494289434097430064284737019812080830246794233831 : Int) * 4374273152116355061996081 * (14612969324960692793146398361118468622765766952120453237771936998675982788644550996235943767894802722223033088260448694014752690294428336039977706989861742837760 : Int) = (257498726778019019427666605936742772442346827422691289798697165850453308569611704351719177253431494289434097430064284737019812080830246794233831 : Int) * 14651711019473230941499931887041940578177393811693524321074050816379394452492972316093271725482925352354512815856425536142886117735596733817576612193004547536921 * (4362706806455533945487360 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G018082P02LogY) * q11EdgeS002G018082P02LogP6) / ((1 : Rat) - (q11EdgeS002G018082P02LogY ^ 2))) = N3.frac (257498726778019019427666605936742772442346827422691289798697165850453308569611704351719177253431494289434097430064284737019812080830246794233831) (14612969324960692793146398361118468622765766952120453237771936998675982788644550996235943767894802722223033088260448694014752690294428336039977706989861742837760) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (14612969324960692793146398361118468622765766952120453237771936998675982788644550996235943767894802722223033088260448694014752690294428336039977706989861742837760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7306484662480346396573199180559234311382883476060226618885968499337991394322275498117971883947401361111516544130224347007376345147214168019988853494930871418880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (257498726778019019427666605936742772442346827422691289798697165850453308569611704351719177253431494289434097430064284737019812080830246794233831 : Int) * (7306484662480346396573199180559234311382883476060226618885968499337991394322275498117971883947401361111516544130224347007376345147214168019988853494930871418880 : Int) = (257498726778019019427666605936742772442346827422691289798697165850453308569611704351719177253431494289434097430064284737019812080830246794233831 : Int) * 1 * 14612969324960692793146398361118468622765766952120453237771936998675982788644550996235943767894802722223033088260448694014752690294428336039977706989861742837760 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G018082P02LogY) * q11EdgeS002G018082P02LogP6) / ((1 : Rat) - (q11EdgeS002G018082P02LogY ^ 2)))) = N3.frac (257498726778019019427666605936742772442346827422691289798697165850453308569611704351719177253431494289434097430064284737019812080830246794233831) (7306484662480346396573199180559234311382883476060226618885968499337991394322275498117971883947401361111516544130224347007376345147214168019988853494930871418880) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G018082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G018082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G018082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G018082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((495982340733 : Int) * 1099511627776 - (991964681465 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G018082P02LogUp - q11EdgeS002G018082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (991964681465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (991964681465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (991964681465 : Int) = (1 : Int) * 1099511627776 * (991964681465 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G018082P02LogUp - q11EdgeS002G018082P02LogDown) / q11EdgeS002G018082P02LogDown) = N3.frac (1) (991964681465) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2274364750799841688139040464765055323375255852614083461701148754346683743731689819716994406572413172492573247479702757260909114328581855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7306484662480346396573199180559234311382883476060226618885968499337991394322275498117971883947401361111516544130224347007376345147214168019988853494930871418880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (80371331287283810362305190986151577425211718236662492807745653492717905337545030479297690723421414972226681985432467817081139796619355848219877388444239585607680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-234109193252779424392148110761504189167024337277986508043680803545171683014151172177306392684723465565754451770704502670430375006902552 : Int) * 7306484662480346396573199180559234311382883476060226618885968499337991394322275498117971883947401361111516544130224347007376345147214168019988853494930871418880 - (257498726778019019427666605936742772442346827422691289798697165850453308569611704351719177253431494289434097430064284737019812080830246794233831 : Int) * 2274364750799841688139040464765055323375255852614083461701148754346683743731689819716994406572413172492573247479702757260909114328581855) * (80371331287283810362305190986151577425211718236662492807745653492717905337545030479297690723421414972226681985432467817081139796619355848219877388444239585607680 : Int) = (-8272933143947492369772470805659246865381284846510679101443566710762414559946700434610130244792499060095459291432472139023472595720402510959296897715297245288173 : Int) * 2274364750799841688139040464765055323375255852614083461701148754346683743731689819716994406572413172492573247479702757260909114328581855 * 7306484662480346396573199180559234311382883476060226618885968499337991394322275498117971883947401361111516544130224347007376345147214168019988853494930871418880 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G018082P02LogY * q11EdgeS002G018082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G018082P02LogY) * q11EdgeS002G018082P02LogP6) / ((1 : Rat) - (q11EdgeS002G018082P02LogY ^ 2))))) = N3.frac (-8272933143947492369772470805659246865381284846510679101443566710762414559946700434610130244792499060095459291432472139023472595720402510959296897715297245288173) (80371331287283810362305190986151577425211718236662492807745653492717905337545030479297690723421414972226681985432467817081139796619355848219877388444239585607680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G018082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (80371331287283810362305190986151577425211718236662492807745653492717905337545030479297690723421414972226681985432467817081139796619355848219877388444239585607680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (7664807442406064068060416315665395491143390487352608948492589329978743108515265510492104599325314995978038977187392026622880916273055634328830469936775168000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-8272933143947492369772470805659246865381284846510679101443566710762414559946700434610130244792499060095459291432472139023472595720402510959296897715297245288173 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 80371331287283810362305190986151577425211718236662492807745653492717905337545030479297690723421414972226681985432467817081139796619355848219877388444239585607680) * (7664807442406064068060416315665395491143390487352608948492589329978743108515265510492104599325314995978038977187392026622880916273055634328830469936775168000000000000000000000 : Int) = (9836710950404424055731722286109636793570031234524659670925064027592665935415216454117192364112187472255849469900227734400759632443556244915680931833448098428050444289545485987 : Int) * 80371331287283810362305190986151577425211718236662492807745653492717905337545030479297690723421414972226681985432467817081139796619355848219877388444239585607680 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G018082P02LogY * q11EdgeS002G018082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G018082P02LogY) * q11EdgeS002G018082P02LogP6) / ((1 : Rat) - (q11EdgeS002G018082P02LogY ^ 2))))) + ((q11EdgeS002G018082P02LogK : Rat) * L2.lo)) = N3.frac (9836710950404424055731722286109636793570031234524659670925064027592665935415216454117192364112187472255849469900227734400759632443556244915680931833448098428050444289545485987) (7664807442406064068060416315665395491143390487352608948492589329978743108515265510492104599325314995978038977187392026622880916273055634328830469936775168000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2274364750799841688139040464765055323375255852614083461701148754346683743731689819716994406572413172492573247479702757260909114328581855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7306484662480346396573199180559234311382883476060226618885968499337991394322275498117971883947401361111516544130224347007376345147214168019988853494930871418880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (80371331287283810362305190986151577425211718236662492807745653492717905337545030479297690723421414972226681985432467817081139796619355848219877388444239585607680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-234109193252779424392148110761504189167024337277986508043680803545171683014151172177306392684723465565754451770704502670430375006902552 : Int) * 7306484662480346396573199180559234311382883476060226618885968499337991394322275498117971883947401361111516544130224347007376345147214168019988853494930871418880 + (257498726778019019427666605936742772442346827422691289798697165850453308569611704351719177253431494289434097430064284737019812080830246794233831 : Int) * 2274364750799841688139040464765055323375255852614083461701148754346683743731689819716994406572413172492573247479702757260909114328581855) * (80371331287283810362305190986151577425211718236662492807745653492717905337545030479297690723421414972226681985432467817081139796619355848219877388444239585607680 : Int) = (-8272933143947486704800481689240819456715954238169685369813363411554038988609051724637341713335003322273559715939597771473329134306138296523431119449867772143891 : Int) * 2274364750799841688139040464765055323375255852614083461701148754346683743731689819716994406572413172492573247479702757260909114328581855 * 7306484662480346396573199180559234311382883476060226618885968499337991394322275498117971883947401361111516544130224347007376345147214168019988853494930871418880 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G018082P02LogY * q11EdgeS002G018082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G018082P02LogY) * q11EdgeS002G018082P02LogP6) / ((1 : Rat) - (q11EdgeS002G018082P02LogY ^ 2))))) = N3.frac (-8272933143947486704800481689240819456715954238169685369813363411554038988609051724637341713335003322273559715939597771473329134306138296523431119449867772143891) (80371331287283810362305190986151577425211718236662492807745653492717905337545030479297690723421414972226681985432467817081139796619355848219877388444239585607680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (80371331287283810362305190986151577425211718236662492807745653492717905337545030479297690723421414972226681985432467817081139796619355848219877388444239585607680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (991964681465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (80371331287283810362305190986151577425211718236662492807745653492717905337545030479297690723421414972226681985432467817081139796619355848219877388444239585607680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-8272933143947486704800481689240819456715954238169685369813363411554038988609051724637341713335003322273559715939597771473329134306138296523431119449867772143891 : Int) * 991964681465 + (1 : Int) * 80371331287283810362305190986151577425211718236662492807745653492717905337545030479297690723421414972226681985432467817081139796619355848219877388444239585607680) * (80371331287283810362305190986151577425211718236662492807745653492717905337545030479297690723421414972226681985432467817081139796619355848219877388444239585607680 : Int) = (-8272933143866464332946893075988180388386388973484657869163746326038396815530568605886009497042185322085848350352236806766452015937865182820331081378776045758739 : Int) * 80371331287283810362305190986151577425211718236662492807745653492717905337545030479297690723421414972226681985432467817081139796619355848219877388444239585607680 * 991964681465 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G018082P02LogY * q11EdgeS002G018082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G018082P02LogY) * q11EdgeS002G018082P02LogP6) / ((1 : Rat) - (q11EdgeS002G018082P02LogY ^ 2))))) + ((q11EdgeS002G018082P02LogUp - q11EdgeS002G018082P02LogDown) / q11EdgeS002G018082P02LogDown)) = N3.frac (-8272933143866464332946893075988180388386388973484657869163746326038396815530568605886009497042185322085848350352236806766452015937865182820331081378776045758739) (80371331287283810362305190986151577425211718236662492807745653492717905337545030479297690723421414972226681985432467817081139796619355848219877388444239585607680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G018082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (80371331287283810362305190986151577425211718236662492807745653492717905337545030479297690723421414972226681985432467817081139796619355848219877388444239585607680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (7664807442406064068060416315665395491143390487352608948492589329978743108515265510492104599325314995978038977187392026622880916273055634328830469936775168000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-8272933143866464332946893075988180388386388973484657869163746326038396815530568605886009497042185322085848350352236806766452015937865182820331081378776045758739 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 80371331287283810362305190986151577425211718236662492807745653492717905337545030479297690723421414972226681985432467817081139796619355848219877388444239585607680) * (7664807442406064068060416315665395491143390487352608948492589329978743108515265510492104599325314995978038977187392026622880916273055634328830469936775168000000000000000000000 : Int) = (9836710950412151491509989230255376739717902848503839471638626403729192303559406587756485706552354307942362066271599782035024954533075961538331850405851044063452528142016692573 : Int) * 80371331287283810362305190986151577425211718236662492807745653492717905337545030479297690723421414972226681985432467817081139796619355848219877388444239585607680 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G018082P02LogY * q11EdgeS002G018082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G018082P02LogY) * q11EdgeS002G018082P02LogP6) / ((1 : Rat) - (q11EdgeS002G018082P02LogY ^ 2))))) + ((q11EdgeS002G018082P02LogUp - q11EdgeS002G018082P02LogDown) / q11EdgeS002G018082P02LogDown)) + ((q11EdgeS002G018082P02LogK : Rat) * L2.hi)) = N3.frac (9836710950412151491509989230255376739717902848503839471638626403729192303559406587756485706552354307942362066271599782035024954533075961538331850405851044063452528142016692573) (7664807442406064068060416315665395491143390487352608948492589329978743108515265510492104599325314995978038977187392026622880916273055634328830469936775168000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (7664807442406064068060416315665395491143390487352608948492589329978743108515265510492104599325314995978038977187392026622880916273055634328830469936775168000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1411069769242 : Int) * 7664807442406064068060416315665395491143390487352608948492589329978743108515265510492104599325314995978038977187392026622880916273055634328830469936775168000000000000000000000 ≤ (9836710950404424055731722286109636793570031234524659670925064027592665935415216454117192364112187472255849469900227734400759632443556244915680931833448098428050444289545485987 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 883269249878280499961299925955063201227535955135359095258270429936860781317626499009832436410271748131143365540520316259850694839720466215260186041828163038161156759367974912 rfl
  have hInt115 : (9836710950404424055731722286109636793570031234524659670925064027592665935415216454117192364112187472255849469900227734400759632443556244915680931833448098428050444289545485987 : Int) * 1099511627776 < ((1411069769242 : Int)+1) * 7664807442406064068060416315665395491143390487352608948492589329978743108515265510492104599325314995978038977187392026622880916273055634328830469936775168000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6781538192527783568099116389710332289915854532217249853234318900041882327197639011482272162915043247846895611646871710363030221433335168113570283894947004961838843240632025087 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G018082P02LogY * q11EdgeS002G018082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G018082P02LogY) * q11EdgeS002G018082P02LogP6) / ((1 : Rat) - (q11EdgeS002G018082P02LogY ^ 2))))) + ((q11EdgeS002G018082P02LogK : Rat) * L2.lo))) = N3.frac (1411069769242) 1099511627776 := root129_rdn_cert (1411069769242 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (7664807442406064068060416315665395491143390487352608948492589329978743108515265510492104599325314995978038977187392026622880916273055634328830469936775168000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1411069769244 : Int)-1) * 7664807442406064068060416315665395491143390487352608948492589329978743108515265510492104599325314995978038977187392026622880916273055634328830469936775168000000000000000000000 < (9836710950412151491509989230255376739717902848503839471638626403729192303559406587756485706552354307942362066271599782035024954533075961538331850405851044063452528142016692573 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1714867298569005593836685575322566794196444723731004652348166148522043787780758769265349227773548037168455489210402494153722992383821463650822583463232823931222550302999707647 rfl
  have hInt119 : (9836710950412151491509989230255376739717902848503839471638626403729192303559406587756485706552354307942362066271599782035024954533075961538331850405851044063452528142016692573 : Int) * 1099511627776 ≤ (1411069769244 : Int) * 7664807442406064068060416315665395491143390487352608948492589329978743108515265510492104599325314995978038977187392026622880916273055634328830469936775168000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5949940143837058474223730740342828696946945763621604296144423181456699320734506741226755371551766958809583487976989532469157923889234170678007886473542344068777449697000292352 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G018082P02LogY * q11EdgeS002G018082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G018082P02LogY) * q11EdgeS002G018082P02LogP6) / ((1 : Rat) - (q11EdgeS002G018082P02LogY ^ 2))))) + ((q11EdgeS002G018082P02LogUp - q11EdgeS002G018082P02LogDown) / q11EdgeS002G018082P02LogDown)) + ((q11EdgeS002G018082P02LogK : Rat) * L2.hi))) = N3.frac (1411069769244) 1099511627776 := root129_rup_cert (1411069769244 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G018082P02LogPositive.lo = N3.frac (705534884621) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G018082P02LogPositive.hi = N3.frac (352767442311) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1411069769242 : Int) * 549755813888 = (705534884621 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G018082P02LogY * q11EdgeS002G018082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G018082P02LogY) * q11EdgeS002G018082P02LogP6) / ((1 : Rat) - (q11EdgeS002G018082P02LogY ^ 2))))) + ((q11EdgeS002G018082P02LogK : Rat) * L2.lo))) = q11EdgeS002G018082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1411069769244 : Int) * 274877906944 = (352767442311 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G018082P02LogY * q11EdgeS002G018082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G018082P02LogY) * q11EdgeS002G018082P02LogP6) / ((1 : Rat) - (q11EdgeS002G018082P02LogY ^ 2))))) + ((q11EdgeS002G018082P02LogUp - q11EdgeS002G018082P02LogDown) / q11EdgeS002G018082P02LogDown)) + ((q11EdgeS002G018082P02LogK : Rat) * L2.hi))) = q11EdgeS002G018082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G018082P02LogValue : QI := ⟨((705534884621 : Rat) / 549755813888), ((352767442311 : Rat) / 274877906944)⟩
theorem q11EdgeS002G018082P02LogValue_exact : logI q11EdgeS002G018082P02LogArgument = q11EdgeS002G018082P02LogValue := by
  refine q11LogI082_exact q11EdgeS002G018082P02LogArgument q11EdgeS002G018082P02LogK q11EdgeS002G018082P02LogPositive q11EdgeS002G018082P02LogValue q11EdgeS002G018082P02LogK_exact q11EdgeS002G018082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082P02LogArgument = N3.frac (22279154365355470314334953877739876900041) (6173654601676642407004213614276025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6173654601676642407004213614276025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6173654601676642407004213614276024999999 rfl
  have hInt7 : (0 : Int) * 6173654601676642407004213614276025000000 < (22279154365355470314334953877739876900041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22279154365355470314334953877739876900040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G018082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G018082P02LogPositive.lo = N3.frac (705534884621) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G018082P02LogPositive.hi = N3.frac (352767442311) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G018082P02LogValue.lo = N3.frac (705534884621) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G018082P02LogValue.hi = N3.frac (352767442311) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (705534884621 : Int) * 549755813888 = (705534884621 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G018082P02LogPositive.lo = q11EdgeS002G018082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (352767442311 : Int) * 274877906944 = (352767442311 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G018082P02LogPositive.hi = q11EdgeS002G018082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G018082P02AtanMagnitude : Rat := ((148646465800748153821 : Rat) / 13541882081250000000)
def q11EdgeS002G018082P02AtanReduced : Rat := ((13541882081250000000 : Rat) / 148646465800748153821)
def q11EdgeS002G018082P02AtanRatio : Rat := ((13541882081250000000 : Rat) / 148646465800748153821)
def q11EdgeS002G018082P02AtanDown : Rat := ((25041726909 : Rat) / 274877906944)
def q11EdgeS002G018082P02AtanUp : Rat := ((100166907637 : Rat) / 1099511627776)
def q11EdgeS002G018082P02AtanIndex : Nat := 0
theorem q11EdgeS002G018082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G018082P02AtanArgument = q11EdgeS002G018082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G018082P02AtanArgument = N3.frac (148646465800748153821) (13541882081250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13541882081250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13541882081249999999 rfl
  have hInt5 : (0 : Int) * 13541882081250000000 ≤ (148646465800748153821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148646465800748153821 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G018082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G018082P02AtanMagnitude = N3.frac (148646465800748153821) (13541882081250000000) := rfl
  have hInt8 : (13541882081250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13541882081250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (148646465800748153821 : Int) * 13541882081250000000 = (148646465800748153821 : Int) * 13541882081250000000 := rfl
  have hBridge11 : q11EdgeS002G018082P02AtanArgument = q11EdgeS002G018082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G018082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G018082P02AtanMagnitude = q11EdgeS002G018082P02AtanReduced := by
  have hBridge1 : q11EdgeS002G018082P02AtanMagnitude = N3.frac (148646465800748153821) (13541882081250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13541882081250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13541882081249999999 rfl
  have hInt5 : (1 : Int) * 13541882081250000000 < (148646465800748153821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 135104583719498153820 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G018082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (13541882081250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (148646465800748153821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (148646465800748153821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 13541882081250000000 * (148646465800748153821 : Int) = (13541882081250000000 : Int) * 1 * (148646465800748153821 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G018082P02AtanMagnitude) = N3.frac (13541882081250000000) (148646465800748153821) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G018082P02AtanReduced = N3.frac (13541882081250000000) (148646465800748153821) := rfl
  have hInt14 : (148646465800748153821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (148646465800748153821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (13541882081250000000 : Int) * 148646465800748153821 = (13541882081250000000 : Int) * 148646465800748153821 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G018082P02AtanMagnitude) = q11EdgeS002G018082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G018082P02AtanIndex_exact : atIdx q11EdgeS002G018082P02AtanReduced = q11EdgeS002G018082P02AtanIndex := by
  have hBridge1 : q11EdgeS002G018082P02AtanReduced = N3.frac (13541882081250000000) (148646465800748153821) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (148646465800748153821 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148646465800748153820 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (13541882081250000000 : Int) * 8 < (1 : Int) * 148646465800748153821 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40311409150748153820 rfl
  have hBridge13 : q11EdgeS002G018082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G018082P02AtanIndex]
theorem q11EdgeS002G018082P02AtanRatio_exact : (q11EdgeS002G018082P02AtanReduced - (q11EdgeS002G018082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G018082P02AtanReduced * ((q11EdgeS002G018082P02AtanIndex : Rat) / 4)) = q11EdgeS002G018082P02AtanRatio := by
  have hBridge1 : q11EdgeS002G018082P02AtanReduced = N3.frac (13541882081250000000) (148646465800748153821) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G018082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G018082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G018082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G018082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (148646465800748153821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (148646465800748153821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((13541882081250000000 : Int) * 1 - (0 : Int) * 148646465800748153821) * (148646465800748153821 : Int) = (13541882081250000000 : Int) * 148646465800748153821 * 1 := rfl
  have hBridge16 : (q11EdgeS002G018082P02AtanReduced - ((q11EdgeS002G018082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (13541882081250000000) (148646465800748153821) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (148646465800748153821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13541882081250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 148646465800748153821 * 1 := rfl
  have hBridge22 : (q11EdgeS002G018082P02AtanReduced * ((q11EdgeS002G018082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G018082P02AtanReduced * ((q11EdgeS002G018082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (148646465800748153821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (148646465800748153821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (13541882081250000000 : Int) * 1 * (148646465800748153821 : Int) = (13541882081250000000 : Int) * 148646465800748153821 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G018082P02AtanReduced - ((q11EdgeS002G018082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G018082P02AtanReduced * ((q11EdgeS002G018082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (13541882081250000000) (148646465800748153821) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G018082P02AtanRatio = N3.frac (13541882081250000000) (148646465800748153821) := rfl
  have hInt35 : (148646465800748153821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (148646465800748153821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (13541882081250000000 : Int) * 148646465800748153821 = (13541882081250000000 : Int) * 148646465800748153821 := rfl
  have hBridge38 : ((q11EdgeS002G018082P02AtanReduced - ((q11EdgeS002G018082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G018082P02AtanReduced * ((q11EdgeS002G018082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G018082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G018082P02AtanDown_exact : rdn q11EdgeS002G018082P02AtanRatio = q11EdgeS002G018082P02AtanDown := by
  have hBridge1 : q11EdgeS002G018082P02AtanRatio = N3.frac (13541882081250000000) (148646465800748153821) := rfl
  have hInt2 : 0 < (148646465800748153821 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (100166907636 : Int) * 148646465800748153821 ≤ (13541882081250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24461085314372522844 rfl
  have hInt4 : (13541882081250000000 : Int) * 1099511627776 < ((100166907636 : Int)+1) * 148646465800748153821 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 124185380486375630976 rfl
  have hBridge5 : (rdn q11EdgeS002G018082P02AtanRatio) = N3.frac (100166907636) 1099511627776 := root129_rdn_cert (100166907636 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G018082P02AtanDown = N3.frac (25041726909) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (100166907636 : Int) * 274877906944 = (25041726909 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G018082P02AtanRatio) = q11EdgeS002G018082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G018082P02AtanUp_exact : rup q11EdgeS002G018082P02AtanRatio = q11EdgeS002G018082P02AtanUp := by
  have hBridge1 : q11EdgeS002G018082P02AtanRatio = N3.frac (13541882081250000000) (148646465800748153821) := rfl
  have hInt2 : 0 < (148646465800748153821 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((100166907637 : Int)-1) * 148646465800748153821 < (13541882081250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24461085314372522843 rfl
  have hInt4 : (13541882081250000000 : Int) * 1099511627776 ≤ (100166907637 : Int) * 148646465800748153821 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124185380486375630977 rfl
  have hBridge5 : (rup q11EdgeS002G018082P02AtanRatio) = N3.frac (100166907637) 1099511627776 := root129_rup_cert (100166907637 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G018082P02AtanUp = N3.frac (100166907637) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (100166907637 : Int) * 1099511627776 = (100166907637 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G018082P02AtanRatio) = q11EdgeS002G018082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G018082P02AtanH0 : Rat := ((945500828442090585513521426202524634958720185582456819167344766328870275437024059811283297372223698118717847171767397 : Rat) / (385 * 2 ^ 380))
def q11EdgeS002G018082P02AtanH1 : Rat := ((12486024122376968413686566629250027388650181429954647865048780033336331915148372441539571349769 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS002G018082P02AtanH2 : Rat := ((33019014485270668602078806943910899350348817156722539639623948844788437 : Rat) / (385 * 2 ^ 228))
def q11EdgeS002G018082P02AtanH3 : Rat := ((62396276645712222933475966864979549676217665335 : Rat) / (77 * 2 ^ 152))
def q11EdgeS002G018082P02AtanH4 : Rat := ((825492708205793145361967 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G018082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G018082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G018082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G018082P02AtanP1 : Rat := ((627088086584934694281 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G018082P02AtanP2 : Rat := ((393239468336754552085483468905606934106961 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G018082P02AtanP3 : Rat := ((246595785768972423709855640380514930839842854415254944288990041 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G018082P02AtanP4 : Rat := ((154637279457773385930751248020765424527399407696198210837688937544105602546588655521 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G018082P02AtanP5 : Rat := ((96971195689874940189132365611835286219549979065292156959586991490229482477754119399145353082638957775401 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G018082P02AtanP6 : Rat := ((60809481559016942527487516178831309180480962813554726988555603813209377207107299244283481714613722378486250667540651797181681 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G018082P02AtanH6_exact : hsum (-q11EdgeS002G018082P02AtanDown ^ 2) 6 0 = q11EdgeS002G018082P02AtanH6 := by
  have hBridge1 : q11EdgeS002G018082P02AtanDown = N3.frac (25041726909) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25041726909 : Int) * (25041726909 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (627088086584934694281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G018082P02AtanDown * q11EdgeS002G018082P02AtanDown) = N3.frac (627088086584934694281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P02AtanDown ^ 2) = (q11EdgeS002G018082P02AtanDown * q11EdgeS002G018082P02AtanDown) := pow_two q11EdgeS002G018082P02AtanDown
  have hBridge8 : (q11EdgeS002G018082P02AtanDown ^ 2) = N3.frac (627088086584934694281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082P02AtanDown ^ 2)) = N3.frac (-627088086584934694281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (627088086584934694281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G018082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G018082P02AtanH5_exact : hsum (-q11EdgeS002G018082P02AtanDown ^ 2) 5 1 = q11EdgeS002G018082P02AtanH5 := by
  have hBridge1 : q11EdgeS002G018082P02AtanDown = N3.frac (25041726909) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25041726909 : Int) * (25041726909 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (627088086584934694281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G018082P02AtanDown * q11EdgeS002G018082P02AtanDown) = N3.frac (627088086584934694281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P02AtanDown ^ 2) = (q11EdgeS002G018082P02AtanDown * q11EdgeS002G018082P02AtanDown) := pow_two q11EdgeS002G018082P02AtanDown
  have hBridge8 : (q11EdgeS002G018082P02AtanDown ^ 2) = N3.frac (627088086584934694281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082P02AtanDown ^ 2)) = N3.frac (-627088086584934694281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (627088086584934694281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-627088086584934694281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G018082P02AtanDown ^ 2)) * q11EdgeS002G018082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G018082P02AtanDown ^ 2)) * q11EdgeS002G018082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G018082P02AtanDown ^ 2)) * q11EdgeS002G018082P02AtanH6)) = q11EdgeS002G018082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082P02AtanDown ^ 2) 5 0 q11EdgeS002G018082P02AtanH6 q11EdgeS002G018082P02AtanH5 q11EdgeS002G018082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_aea36088b545854d : q11EdgeS002G018082P02AtanH4 = N3.frac (825492708205793145361967) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G018082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P02AtanH4_exact : hsum (-q11EdgeS002G018082P02AtanDown ^ 2) 4 2 = q11EdgeS002G018082P02AtanH4 := by
  have hBridge1 : q11EdgeS002G018082P02AtanDown = N3.frac (25041726909) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25041726909 : Int) * (25041726909 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (627088086584934694281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G018082P02AtanDown * q11EdgeS002G018082P02AtanDown) = N3.frac (627088086584934694281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P02AtanDown ^ 2) = (q11EdgeS002G018082P02AtanDown * q11EdgeS002G018082P02AtanDown) := pow_two q11EdgeS002G018082P02AtanDown
  have hBridge8 : (q11EdgeS002G018082P02AtanDown ^ 2) = N3.frac (627088086584934694281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082P02AtanDown ^ 2)) = N3.frac (-627088086584934694281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (627088086584934694281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082P02AtanH4 = N3.frac (825492708205793145361967) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_aea36088b545854d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-627088086584934694281 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-627088086584934694281 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G018082P02AtanDown ^ 2)) * q11EdgeS002G018082P02AtanH5) = N3.frac (-627088086584934694281) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-627088086584934694281 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (825492708205793145361967 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G018082P02AtanDown ^ 2)) * q11EdgeS002G018082P02AtanH5)) = N3.frac (825492708205793145361967) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (825492708205793145361967 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (825492708205793145361967 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G018082P02AtanDown ^ 2)) * q11EdgeS002G018082P02AtanH5)) = q11EdgeS002G018082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082P02AtanDown ^ 2) 4 1 q11EdgeS002G018082P02AtanH5 q11EdgeS002G018082P02AtanH4 q11EdgeS002G018082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a7a2e867d2bd7c91 : q11EdgeS002G018082P02AtanH3 = N3.frac (62396276645712222933475966864979549676217665335) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G018082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P02AtanH3_exact : hsum (-q11EdgeS002G018082P02AtanDown ^ 2) 3 3 = q11EdgeS002G018082P02AtanH3 := by
  have hBridge1 : q11EdgeS002G018082P02AtanDown = N3.frac (25041726909) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25041726909 : Int) * (25041726909 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (627088086584934694281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G018082P02AtanDown * q11EdgeS002G018082P02AtanDown) = N3.frac (627088086584934694281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P02AtanDown ^ 2) = (q11EdgeS002G018082P02AtanDown * q11EdgeS002G018082P02AtanDown) := pow_two q11EdgeS002G018082P02AtanDown
  have hBridge8 : (q11EdgeS002G018082P02AtanDown ^ 2) = N3.frac (627088086584934694281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082P02AtanDown ^ 2)) = N3.frac (-627088086584934694281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (627088086584934694281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082P02AtanH3 = N3.frac (62396276645712222933475966864979549676217665335) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a7a2e867d2bd7c91
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082P02AtanH4 = N3.frac (825492708205793145361967) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_aea36088b545854d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-627088086584934694281 : Int) * (825492708205793145361967 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-57517404764287404726945112971176617803312303 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082P02AtanDown ^ 2)) * q11EdgeS002G018082P02AtanH4) = N3.frac (-57517404764287404726945112971176617803312303) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-57517404764287404726945112971176617803312303 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62396276645712222933475966864979549676217665335 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G018082P02AtanDown ^ 2)) * q11EdgeS002G018082P02AtanH4)) = N3.frac (62396276645712222933475966864979549676217665335) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62396276645712222933475966864979549676217665335 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62396276645712222933475966864979549676217665335 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G018082P02AtanDown ^ 2)) * q11EdgeS002G018082P02AtanH4)) = q11EdgeS002G018082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082P02AtanDown ^ 2) 3 2 q11EdgeS002G018082P02AtanH4 q11EdgeS002G018082P02AtanH3 q11EdgeS002G018082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6b23e6ab55ba1049 : q11EdgeS002G018082P02AtanH2 = N3.frac (33019014485270668602078806943910899350348817156722539639623948844788437) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G018082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P02AtanH2_exact : hsum (-q11EdgeS002G018082P02AtanDown ^ 2) 2 4 = q11EdgeS002G018082P02AtanH2 := by
  have hBridge1 : q11EdgeS002G018082P02AtanDown = N3.frac (25041726909) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25041726909 : Int) * (25041726909 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (627088086584934694281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G018082P02AtanDown * q11EdgeS002G018082P02AtanDown) = N3.frac (627088086584934694281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P02AtanDown ^ 2) = (q11EdgeS002G018082P02AtanDown * q11EdgeS002G018082P02AtanDown) := pow_two q11EdgeS002G018082P02AtanDown
  have hBridge8 : (q11EdgeS002G018082P02AtanDown ^ 2) = N3.frac (627088086584934694281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082P02AtanDown ^ 2)) = N3.frac (-627088086584934694281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (627088086584934694281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082P02AtanH2 = N3.frac (33019014485270668602078806943910899350348817156722539639623948844788437) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6b23e6ab55ba1049
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082P02AtanH3 = N3.frac (62396276645712222933475966864979549676217665335) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a7a2e867d2bd7c91
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-627088086584934694281 : Int) * (62396276645712222933475966864979549676217665335 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-39127961731783924990191128659457127914428954369489131419139796449135 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082P02AtanDown ^ 2)) * q11EdgeS002G018082P02AtanH3) = N3.frac (-39127961731783924990191128659457127914428954369489131419139796449135) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-39127961731783924990191128659457127914428954369489131419139796449135 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33019014485270668602078806943910899350348817156722539639623948844788437 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G018082P02AtanDown ^ 2)) * q11EdgeS002G018082P02AtanH3)) = N3.frac (33019014485270668602078806943910899350348817156722539639623948844788437) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33019014485270668602078806943910899350348817156722539639623948844788437 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33019014485270668602078806943910899350348817156722539639623948844788437 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G018082P02AtanDown ^ 2)) * q11EdgeS002G018082P02AtanH3)) = q11EdgeS002G018082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082P02AtanDown ^ 2) 2 3 q11EdgeS002G018082P02AtanH3 q11EdgeS002G018082P02AtanH2 q11EdgeS002G018082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_58d62a61946db722 : q11EdgeS002G018082P02AtanH1 = N3.frac (12486024122376968413686566629250027388650181429954647865048780033336331915148372441539571349769) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G018082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P02AtanH1_exact : hsum (-q11EdgeS002G018082P02AtanDown ^ 2) 1 5 = q11EdgeS002G018082P02AtanH1 := by
  have hBridge1 : q11EdgeS002G018082P02AtanDown = N3.frac (25041726909) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25041726909 : Int) * (25041726909 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (627088086584934694281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G018082P02AtanDown * q11EdgeS002G018082P02AtanDown) = N3.frac (627088086584934694281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P02AtanDown ^ 2) = (q11EdgeS002G018082P02AtanDown * q11EdgeS002G018082P02AtanDown) := pow_two q11EdgeS002G018082P02AtanDown
  have hBridge8 : (q11EdgeS002G018082P02AtanDown ^ 2) = N3.frac (627088086584934694281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082P02AtanDown ^ 2)) = N3.frac (-627088086584934694281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (627088086584934694281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082P02AtanH1 = N3.frac (12486024122376968413686566629250027388650181429954647865048780033336331915148372441539571349769) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_58d62a61946db722
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082P02AtanH2 = N3.frac (33019014485270668602078806943910899350348817156722539639623948844788437) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6b23e6ab55ba1049
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-627088086584934694281 : Int) * (33019014485270668602078806943910899350348817156722539639623948844788437 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-20705830614488625909019603783914027808954625009173146289948378228885630464593889516718828797 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082P02AtanDown ^ 2)) * q11EdgeS002G018082P02AtanH2) = N3.frac (-20705830614488625909019603783914027808954625009173146289948378228885630464593889516718828797) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-20705830614488625909019603783914027808954625009173146289948378228885630464593889516718828797 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12486024122376968413686566629250027388650181429954647865048780033336331915148372441539571349769 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G018082P02AtanDown ^ 2)) * q11EdgeS002G018082P02AtanH2)) = N3.frac (12486024122376968413686566629250027388650181429954647865048780033336331915148372441539571349769) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12486024122376968413686566629250027388650181429954647865048780033336331915148372441539571349769 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12486024122376968413686566629250027388650181429954647865048780033336331915148372441539571349769 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G018082P02AtanDown ^ 2)) * q11EdgeS002G018082P02AtanH2)) = q11EdgeS002G018082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082P02AtanDown ^ 2) 1 4 q11EdgeS002G018082P02AtanH2 q11EdgeS002G018082P02AtanH1 q11EdgeS002G018082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1bbc1f02c828fa8b : q11EdgeS002G018082P02AtanH0 = N3.frac (945500828442090585513521426202524634958720185582456819167344766328870275437024059811283297372223698118717847171767397) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G018082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P02AtanH0_exact : hsum (-q11EdgeS002G018082P02AtanDown ^ 2) 0 6 = q11EdgeS002G018082P02AtanH0 := by
  have hBridge1 : q11EdgeS002G018082P02AtanDown = N3.frac (25041726909) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25041726909 : Int) * (25041726909 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (627088086584934694281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G018082P02AtanDown * q11EdgeS002G018082P02AtanDown) = N3.frac (627088086584934694281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P02AtanDown ^ 2) = (q11EdgeS002G018082P02AtanDown * q11EdgeS002G018082P02AtanDown) := pow_two q11EdgeS002G018082P02AtanDown
  have hBridge8 : (q11EdgeS002G018082P02AtanDown ^ 2) = N3.frac (627088086584934694281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082P02AtanDown ^ 2)) = N3.frac (-627088086584934694281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (627088086584934694281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082P02AtanH0 = N3.frac (945500828442090585513521426202524634958720185582456819167344766328870275437024059811283297372223698118717847171767397) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1bbc1f02c828fa8b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082P02AtanH1 = N3.frac (12486024122376968413686566629250027388650181429954647865048780033336331915148372441539571349769) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_58d62a61946db722
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-627088086584934694281 : Int) * (12486024122376968413686566629250027388650181429954647865048780033336331915148372441539571349769 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-2609945658651570531942976207181072226011040613117991280161043710792404689627570525872484385944584488191638844990363 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082P02AtanDown ^ 2)) * q11EdgeS002G018082P02AtanH1) = N3.frac (-2609945658651570531942976207181072226011040613117991280161043710792404689627570525872484385944584488191638844990363) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-2609945658651570531942976207181072226011040613117991280161043710792404689627570525872484385944584488191638844990363 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (945500828442090585513521426202524634958720185582456819167344766328870275437024059811283297372223698118717847171767397 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G018082P02AtanDown ^ 2)) * q11EdgeS002G018082P02AtanH1)) = N3.frac (945500828442090585513521426202524634958720185582456819167344766328870275437024059811283297372223698118717847171767397) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (945500828442090585513521426202524634958720185582456819167344766328870275437024059811283297372223698118717847171767397 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (945500828442090585513521426202524634958720185582456819167344766328870275437024059811283297372223698118717847171767397 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G018082P02AtanDown ^ 2)) * q11EdgeS002G018082P02AtanH1)) = q11EdgeS002G018082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082P02AtanDown ^ 2) 0 5 q11EdgeS002G018082P02AtanH1 q11EdgeS002G018082P02AtanH0 q11EdgeS002G018082P02AtanH1_exact hBridge33
theorem q11EdgeS002G018082P02AtanP0_exact : (q11EdgeS002G018082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G018082P02AtanP0 := by
  have hBridge1 : q11EdgeS002G018082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G018082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_724adebb9fad188a : q11EdgeS002G018082P02AtanP1 = N3.frac (627088086584934694281) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G018082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P02AtanP1_exact : (q11EdgeS002G018082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G018082P02AtanP1 := by
  have hBridge1 : q11EdgeS002G018082P02AtanP1 = N3.frac (627088086584934694281) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_724adebb9fad188a
  have hBridge2 : q11EdgeS002G018082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G018082P02AtanDown = N3.frac (25041726909) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25041726909 : Int) * (25041726909 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (627088086584934694281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G018082P02AtanDown * q11EdgeS002G018082P02AtanDown) = N3.frac (627088086584934694281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P02AtanDown ^ 2) = (q11EdgeS002G018082P02AtanDown * q11EdgeS002G018082P02AtanDown) := pow_two q11EdgeS002G018082P02AtanDown
  have hBridge10 : (q11EdgeS002G018082P02AtanDown ^ 2) = N3.frac (627088086584934694281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (627088086584934694281 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (627088086584934694281 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P02AtanP0 * (q11EdgeS002G018082P02AtanDown ^ 2)) = N3.frac (627088086584934694281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (627088086584934694281 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (627088086584934694281 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082P02AtanP0 * (q11EdgeS002G018082P02AtanDown ^ 2)) = q11EdgeS002G018082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P02AtanDown ^ 2) 0 q11EdgeS002G018082P02AtanP0 q11EdgeS002G018082P02AtanP1 q11EdgeS002G018082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_293560c4057ee025 : q11EdgeS002G018082P02AtanP2 = N3.frac (393239468336754552085483468905606934106961) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G018082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P02AtanP2_exact : (q11EdgeS002G018082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G018082P02AtanP2 := by
  have hBridge1 : q11EdgeS002G018082P02AtanP2 = N3.frac (393239468336754552085483468905606934106961) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_293560c4057ee025
  have hBridge2 : q11EdgeS002G018082P02AtanP1 = N3.frac (627088086584934694281) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_724adebb9fad188a
  have hBridge3 : q11EdgeS002G018082P02AtanDown = N3.frac (25041726909) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25041726909 : Int) * (25041726909 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (627088086584934694281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G018082P02AtanDown * q11EdgeS002G018082P02AtanDown) = N3.frac (627088086584934694281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P02AtanDown ^ 2) = (q11EdgeS002G018082P02AtanDown * q11EdgeS002G018082P02AtanDown) := pow_two q11EdgeS002G018082P02AtanDown
  have hBridge10 : (q11EdgeS002G018082P02AtanDown ^ 2) = N3.frac (627088086584934694281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (627088086584934694281 : Int) * (627088086584934694281 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (393239468336754552085483468905606934106961 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P02AtanP1 * (q11EdgeS002G018082P02AtanDown ^ 2)) = N3.frac (393239468336754552085483468905606934106961) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (393239468336754552085483468905606934106961 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (393239468336754552085483468905606934106961 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082P02AtanP1 * (q11EdgeS002G018082P02AtanDown ^ 2)) = q11EdgeS002G018082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P02AtanDown ^ 2) 1 q11EdgeS002G018082P02AtanP1 q11EdgeS002G018082P02AtanP2 q11EdgeS002G018082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f7f6065a7a168829 : q11EdgeS002G018082P02AtanP3 = N3.frac (246595785768972423709855640380514930839842854415254944288990041) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G018082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P02AtanP3_exact : (q11EdgeS002G018082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G018082P02AtanP3 := by
  have hBridge1 : q11EdgeS002G018082P02AtanP3 = N3.frac (246595785768972423709855640380514930839842854415254944288990041) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f7f6065a7a168829
  have hBridge2 : q11EdgeS002G018082P02AtanP2 = N3.frac (393239468336754552085483468905606934106961) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_293560c4057ee025
  have hBridge3 : q11EdgeS002G018082P02AtanDown = N3.frac (25041726909) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25041726909 : Int) * (25041726909 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (627088086584934694281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G018082P02AtanDown * q11EdgeS002G018082P02AtanDown) = N3.frac (627088086584934694281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P02AtanDown ^ 2) = (q11EdgeS002G018082P02AtanDown * q11EdgeS002G018082P02AtanDown) := pow_two q11EdgeS002G018082P02AtanDown
  have hBridge10 : (q11EdgeS002G018082P02AtanDown ^ 2) = N3.frac (627088086584934694281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (393239468336754552085483468905606934106961 : Int) * (627088086584934694281 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (246595785768972423709855640380514930839842854415254944288990041 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P02AtanP2 * (q11EdgeS002G018082P02AtanDown ^ 2)) = N3.frac (246595785768972423709855640380514930839842854415254944288990041) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (246595785768972423709855640380514930839842854415254944288990041 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (246595785768972423709855640380514930839842854415254944288990041 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082P02AtanP2 * (q11EdgeS002G018082P02AtanDown ^ 2)) = q11EdgeS002G018082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P02AtanDown ^ 2) 2 q11EdgeS002G018082P02AtanP2 q11EdgeS002G018082P02AtanP3 q11EdgeS002G018082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_72ed98b08eec2329 : q11EdgeS002G018082P02AtanP4 = N3.frac (154637279457773385930751248020765424527399407696198210837688937544105602546588655521) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G018082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P02AtanP4_exact : (q11EdgeS002G018082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G018082P02AtanP4 := by
  have hBridge1 : q11EdgeS002G018082P02AtanP4 = N3.frac (154637279457773385930751248020765424527399407696198210837688937544105602546588655521) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_72ed98b08eec2329
  have hBridge2 : q11EdgeS002G018082P02AtanP3 = N3.frac (246595785768972423709855640380514930839842854415254944288990041) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f7f6065a7a168829
  have hBridge3 : q11EdgeS002G018082P02AtanDown = N3.frac (25041726909) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25041726909 : Int) * (25041726909 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (627088086584934694281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G018082P02AtanDown * q11EdgeS002G018082P02AtanDown) = N3.frac (627088086584934694281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P02AtanDown ^ 2) = (q11EdgeS002G018082P02AtanDown * q11EdgeS002G018082P02AtanDown) := pow_two q11EdgeS002G018082P02AtanDown
  have hBridge10 : (q11EdgeS002G018082P02AtanDown ^ 2) = N3.frac (627088086584934694281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (246595785768972423709855640380514930839842854415254944288990041 : Int) * (627088086584934694281 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (154637279457773385930751248020765424527399407696198210837688937544105602546588655521 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P02AtanP3 * (q11EdgeS002G018082P02AtanDown ^ 2)) = N3.frac (154637279457773385930751248020765424527399407696198210837688937544105602546588655521) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (154637279457773385930751248020765424527399407696198210837688937544105602546588655521 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (154637279457773385930751248020765424527399407696198210837688937544105602546588655521 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082P02AtanP3 * (q11EdgeS002G018082P02AtanDown ^ 2)) = q11EdgeS002G018082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P02AtanDown ^ 2) 3 q11EdgeS002G018082P02AtanP3 q11EdgeS002G018082P02AtanP4 q11EdgeS002G018082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_23f5da357264619f : q11EdgeS002G018082P02AtanP5 = N3.frac (96971195689874940189132365611835286219549979065292156959586991490229482477754119399145353082638957775401) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G018082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P02AtanP5_exact : (q11EdgeS002G018082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G018082P02AtanP5 := by
  have hBridge1 : q11EdgeS002G018082P02AtanP5 = N3.frac (96971195689874940189132365611835286219549979065292156959586991490229482477754119399145353082638957775401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_23f5da357264619f
  have hBridge2 : q11EdgeS002G018082P02AtanP4 = N3.frac (154637279457773385930751248020765424527399407696198210837688937544105602546588655521) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_72ed98b08eec2329
  have hBridge3 : q11EdgeS002G018082P02AtanDown = N3.frac (25041726909) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25041726909 : Int) * (25041726909 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (627088086584934694281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G018082P02AtanDown * q11EdgeS002G018082P02AtanDown) = N3.frac (627088086584934694281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P02AtanDown ^ 2) = (q11EdgeS002G018082P02AtanDown * q11EdgeS002G018082P02AtanDown) := pow_two q11EdgeS002G018082P02AtanDown
  have hBridge10 : (q11EdgeS002G018082P02AtanDown ^ 2) = N3.frac (627088086584934694281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (154637279457773385930751248020765424527399407696198210837688937544105602546588655521 : Int) * (627088086584934694281 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (96971195689874940189132365611835286219549979065292156959586991490229482477754119399145353082638957775401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P02AtanP4 * (q11EdgeS002G018082P02AtanDown ^ 2)) = N3.frac (96971195689874940189132365611835286219549979065292156959586991490229482477754119399145353082638957775401) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (96971195689874940189132365611835286219549979065292156959586991490229482477754119399145353082638957775401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (96971195689874940189132365611835286219549979065292156959586991490229482477754119399145353082638957775401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082P02AtanP4 * (q11EdgeS002G018082P02AtanDown ^ 2)) = q11EdgeS002G018082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P02AtanDown ^ 2) 4 q11EdgeS002G018082P02AtanP4 q11EdgeS002G018082P02AtanP5 q11EdgeS002G018082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b13d87fba47c2173 : q11EdgeS002G018082P02AtanP6 = N3.frac (60809481559016942527487516178831309180480962813554726988555603813209377207107299244283481714613722378486250667540651797181681) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G018082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P02AtanP6_exact : (q11EdgeS002G018082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G018082P02AtanP6 := by
  have hBridge1 : q11EdgeS002G018082P02AtanP6 = N3.frac (60809481559016942527487516178831309180480962813554726988555603813209377207107299244283481714613722378486250667540651797181681) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_b13d87fba47c2173
  have hBridge2 : q11EdgeS002G018082P02AtanP5 = N3.frac (96971195689874940189132365611835286219549979065292156959586991490229482477754119399145353082638957775401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_23f5da357264619f
  have hBridge3 : q11EdgeS002G018082P02AtanDown = N3.frac (25041726909) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25041726909 : Int) * (25041726909 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (627088086584934694281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G018082P02AtanDown * q11EdgeS002G018082P02AtanDown) = N3.frac (627088086584934694281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P02AtanDown ^ 2) = (q11EdgeS002G018082P02AtanDown * q11EdgeS002G018082P02AtanDown) := pow_two q11EdgeS002G018082P02AtanDown
  have hBridge10 : (q11EdgeS002G018082P02AtanDown ^ 2) = N3.frac (627088086584934694281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (96971195689874940189132365611835286219549979065292156959586991490229482477754119399145353082638957775401 : Int) * (627088086584934694281 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (60809481559016942527487516178831309180480962813554726988555603813209377207107299244283481714613722378486250667540651797181681 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P02AtanP5 * (q11EdgeS002G018082P02AtanDown ^ 2)) = N3.frac (60809481559016942527487516178831309180480962813554726988555603813209377207107299244283481714613722378486250667540651797181681) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (60809481559016942527487516178831309180480962813554726988555603813209377207107299244283481714613722378486250667540651797181681 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (60809481559016942527487516178831309180480962813554726988555603813209377207107299244283481714613722378486250667540651797181681 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082P02AtanP5 * (q11EdgeS002G018082P02AtanDown ^ 2)) = q11EdgeS002G018082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P02AtanDown ^ 2) 5 q11EdgeS002G018082P02AtanP5 q11EdgeS002G018082P02AtanP6 q11EdgeS002G018082P02AtanP5_exact hBridge19
def q11EdgeS002G018082P02AtanSeries : QI := ⟨((23256760020419770400193634732713803257539759847325273145258067330679689481162974479087813692232266906297867849950407869082962216232406106245477862353299 : Rat) / (5005 * 2 ^ 494)), ((23256760020653763916671626187752346327449109359664914488538747876501771987041786886824858244625695058214427925241705335865922859751855790296979565565549 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS002G018082P02AtanShifted : QI := ⟨((23256760020419770400193634732713803257539759847325273145258067330679689481162974479087813692232266906297867849950407869082962216232406106245477862353299 : Rat) / (5005 * 2 ^ 494)), ((23256760020653763916671626187752346327449109359664914488538747876501771987041786886824858244625695058214427925241705335865922859751855790296979565565549 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS002G018082P02AtanPositive : QI := ⟨((7225998110662182214648419936316166754718742143715496686878452847065566343642305906589658430155597566277956226634956355579810691786482997035317205390016013298923744007 : Rat) / (95462799072265625 * 2 ^ 494)), ((7225998110666645286810245847446198014604553484808335842896407501203309154110104425897562852322006576705733302068418852994998771994646547697209431981914449237627622649 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS002G018082P02AtanValue : QI := ⟨((1627217656559 : Rat) / 1099511627776), ((1627217656561 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_cba219a3b66d871d : q11EdgeS002G018082P02AtanSeries.lo = N3.frac (23256760020419770400193634732713803257539759847325273145258067330679689481162974479087813692232266906297867849950407869082962216232406106245477862353299) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G018082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_73c5b8005db81d74 : q11EdgeS002G018082P02AtanSeries.hi = N3.frac (23256760020653763916671626187752346327449109359664914488538747876501771987041786886824858244625695058214427925241705335865922859751855790296979565565549) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G018082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P02AtanSeries_exact : atser q11EdgeS002G018082P02AtanRatio = q11EdgeS002G018082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G018082P02AtanRatio q11EdgeS002G018082P02AtanDown q11EdgeS002G018082P02AtanUp q11EdgeS002G018082P02AtanH0 q11EdgeS002G018082P02AtanP6 q11EdgeS002G018082P02AtanSeries
    q11EdgeS002G018082P02AtanDown_exact q11EdgeS002G018082P02AtanUp_exact q11EdgeS002G018082P02AtanH0_exact q11EdgeS002G018082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082P02AtanDown = N3.frac (25041726909) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G018082P02AtanUp = N3.frac (100166907637) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G018082P02AtanH0 = N3.frac (945500828442090585513521426202524634958720185582456819167344766328870275437024059811283297372223698118717847171767397) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1bbc1f02c828fa8b
  have hBridge7 : q11EdgeS002G018082P02AtanP6 = N3.frac (60809481559016942527487516178831309180480962813554726988555603813209377207107299244283481714613722378486250667540651797181681) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_b13d87fba47c2173
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (25041726909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25041726909 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G018082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (25041726909 : Int) * (945500828442090585513521426202524634958720185582456819167344766328870275437024059811283297372223698118717847171767397 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (23676973538080092363469515081883818834981185375501682766873444409057987919981567133456638409628263170346989390099797170543785873 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G018082P02AtanDown * q11EdgeS002G018082P02AtanH0) = N3.frac (23676973538080092363469515081883818834981185375501682766873444409057987919981567133456638409628263170346989390099797170543785873) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (25041726909 : Int) * (60809481559016942527487516178831309180480962813554726988555603813209377207107299244283481714613722378486250667540651797181681 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (1522774430678773841277490606057012851276548864050421756773461399051988270858350121535889028477051910225994626027871952960883711459554029 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G018082P02AtanDown * q11EdgeS002G018082P02AtanP6) = N3.frac (1522774430678773841277490606057012851276548864050421756773461399051988270858350121535889028477051910225994626027871952960883711459554029) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1522774430678773841277490606057012851276548864050421756773461399051988270858350121535889028477051910225994626027871952960883711459554029 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (1522774430678773841277490606057012851276548864050421756773461399051988270858350121535889028477051910225994626027871952960883711459554029 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G018082P02AtanDown * q11EdgeS002G018082P02AtanP6) / (13 : Rat)) = N3.frac (1522774430678773841277490606057012851276548864050421756773461399051988270858350121535889028477051910225994626027871952960883711459554029) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((23676973538080092363469515081883818834981185375501682766873444409057987919981567133456638409628263170346989390099797170543785873 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (1522774430678773841277490606057012851276548864050421756773461399051988270858350121535889028477051910225994626027871952960883711459554029 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (23256760020419770400193634732713803257539759847325273145258067330679689481162974479087813692232266906297867849950407869082962216232406106245477862353299 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G018082P02AtanDown * q11EdgeS002G018082P02AtanH0) - ((q11EdgeS002G018082P02AtanDown * q11EdgeS002G018082P02AtanP6) / (13 : Rat))) = N3.frac (23256760020419770400193634732713803257539759847325273145258067330679689481162974479087813692232266906297867849950407869082962216232406106245477862353299) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((23676973538080092363469515081883818834981185375501682766873444409057987919981567133456638409628263170346989390099797170543785873 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (1522774430678773841277490606057012851276548864050421756773461399051988270858350121535889028477051910225994626027871952960883711459554029 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (23256760020420942936505257388571586925306423747220756087883386155432405046440244510056374621825849540849795179921281884945003677636185986703301718955629 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G018082P02AtanDown * q11EdgeS002G018082P02AtanH0) + ((q11EdgeS002G018082P02AtanDown * q11EdgeS002G018082P02AtanP6) / (13 : Rat))) = N3.frac (23256760020420942936505257388571586925306423747220756087883386155432405046440244510056374621825849540849795179921281884945003677636185986703301718955629) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((100166907637 : Int) * 274877906944 - (25041726909 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G018082P02AtanUp - q11EdgeS002G018082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((23256760020420942936505257388571586925306423747220756087883386155432405046440244510056374621825849540849795179921281884945003677636185986703301718955629 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (23256760020653763916671626187752346327449109359664914488538747876501771987041786886824858244625695058214427925241705335865922859751855790296979565565549 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G018082P02AtanDown * q11EdgeS002G018082P02AtanH0) + ((q11EdgeS002G018082P02AtanDown * q11EdgeS002G018082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G018082P02AtanUp - q11EdgeS002G018082P02AtanDown)) = N3.frac (23256760020653763916671626187752346327449109359664914488538747876501771987041786886824858244625695058214427925241705335865922859751855790296979565565549) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G018082P02AtanSeries.lo = N3.frac (23256760020419770400193634732713803257539759847325273145258067330679689481162974479087813692232266906297867849950407869082962216232406106245477862353299) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cba219a3b66d871d
  have hBridge52 : q11EdgeS002G018082P02AtanSeries.hi = N3.frac (23256760020653763916671626187752346327449109359664914488538747876501771987041786886824858244625695058214427925241705335865922859751855790296979565565549) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_73c5b8005db81d74
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (23256760020419770400193634732713803257539759847325273145258067330679689481162974479087813692232266906297867849950407869082962216232406106245477862353299 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (23256760020419770400193634732713803257539759847325273145258067330679689481162974479087813692232266906297867849950407869082962216232406106245477862353299 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G018082P02AtanDown * q11EdgeS002G018082P02AtanH0) - ((q11EdgeS002G018082P02AtanDown * q11EdgeS002G018082P02AtanP6) / (13 : Rat))) = q11EdgeS002G018082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (23256760020653763916671626187752346327449109359664914488538747876501771987041786886824858244625695058214427925241705335865922859751855790296979565565549 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (23256760020653763916671626187752346327449109359664914488538747876501771987041786886824858244625695058214427925241705335865922859751855790296979565565549 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G018082P02AtanDown * q11EdgeS002G018082P02AtanH0) + ((q11EdgeS002G018082P02AtanDown * q11EdgeS002G018082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G018082P02AtanUp - q11EdgeS002G018082P02AtanDown)) = q11EdgeS002G018082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c460ef115eb94b8c : q11EdgeS002G018082P02AtanShifted.lo = N3.frac (23256760020419770400193634732713803257539759847325273145258067330679689481162974479087813692232266906297867849950407869082962216232406106245477862353299) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G018082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c762cf4d9a755924 : q11EdgeS002G018082P02AtanShifted.hi = N3.frac (23256760020653763916671626187752346327449109359664914488538747876501771987041786886824858244625695058214427925241705335865922859751855790296979565565549) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G018082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P02AtanShifted_exact : atanS q11EdgeS002G018082P02AtanReduced = q11EdgeS002G018082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G018082P02AtanReduced q11EdgeS002G018082P02AtanRatio q11EdgeS002G018082P02AtanIndex q11EdgeS002G018082P02AtanSeries q11EdgeS002G018082P02AtanShifted
    q11EdgeS002G018082P02AtanIndex_exact q11EdgeS002G018082P02AtanRatio_exact q11EdgeS002G018082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082P02AtanSeries.lo = N3.frac (23256760020419770400193634732713803257539759847325273145258067330679689481162974479087813692232266906297867849950407869082962216232406106245477862353299) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cba219a3b66d871d
  have hBridge5 : q11EdgeS002G018082P02AtanSeries.hi = N3.frac (23256760020653763916671626187752346327449109359664914488538747876501771987041786886824858244625695058214427925241705335865922859751855790296979565565549) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_73c5b8005db81d74
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (23256760020419770400193634732713803257539759847325273145258067330679689481162974479087813692232266906297867849950407869082962216232406106245477862353299 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (23256760020419770400193634732713803257539759847325273145258067330679689481162974479087813692232266906297867849950407869082962216232406106245477862353299 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G018082P02AtanSeries.lo) = N3.frac (23256760020419770400193634732713803257539759847325273145258067330679689481162974479087813692232266906297867849950407869082962216232406106245477862353299) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (23256760020653763916671626187752346327449109359664914488538747876501771987041786886824858244625695058214427925241705335865922859751855790296979565565549 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (23256760020653763916671626187752346327449109359664914488538747876501771987041786886824858244625695058214427925241705335865922859751855790296979565565549 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G018082P02AtanSeries.hi) = N3.frac (23256760020653763916671626187752346327449109359664914488538747876501771987041786886824858244625695058214427925241705335865922859751855790296979565565549) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G018082P02AtanShifted.lo = N3.frac (23256760020419770400193634732713803257539759847325273145258067330679689481162974479087813692232266906297867849950407869082962216232406106245477862353299) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c460ef115eb94b8c
  have hBridge17 : q11EdgeS002G018082P02AtanShifted.hi = N3.frac (23256760020653763916671626187752346327449109359664914488538747876501771987041786886824858244625695058214427925241705335865922859751855790296979565565549) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c762cf4d9a755924
  have hInt18 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (23256760020419770400193634732713803257539759847325273145258067330679689481162974479087813692232266906297867849950407869082962216232406106245477862353299 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (23256760020419770400193634732713803257539759847325273145258067330679689481162974479087813692232266906297867849950407869082962216232406106245477862353299 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G018082P02AtanSeries.lo) = q11EdgeS002G018082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (23256760020653763916671626187752346327449109359664914488538747876501771987041786886824858244625695058214427925241705335865922859751855790296979565565549 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (23256760020653763916671626187752346327449109359664914488538747876501771987041786886824858244625695058214427925241705335865922859751855790296979565565549 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G018082P02AtanSeries.hi) = q11EdgeS002G018082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G018082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_219d34e10a3e8c12 : q11EdgeS002G018082P02AtanPositive.lo = N3.frac (7225998110662182214648419936316166754718742143715496686878452847065566343642305906589658430155597566277956226634956355579810691786482997035317205390016013298923744007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G018082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_725b8f45fcf36825 : q11EdgeS002G018082P02AtanPositive.hi = N3.frac (7225998110666645286810245847446198014604553484808335842896407501203309154110104425897562852322006576705733302068418852994998771994646547697209431981914449237627622649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G018082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P02AtanPositive_exact : atanP q11EdgeS002G018082P02AtanMagnitude = q11EdgeS002G018082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G018082P02AtanMagnitude q11EdgeS002G018082P02AtanReduced q11EdgeS002G018082P02AtanShifted q11EdgeS002G018082P02AtanPositive
    q11EdgeS002G018082P02AtanReduced_exact q11EdgeS002G018082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082P02AtanMagnitude = N3.frac (148646465800748153821) (13541882081250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13541882081250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13541882081249999999 rfl
  have hInt7 : (1 : Int) * 13541882081250000000 < (148646465800748153821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 135104583719498153820 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G018082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G018082P02AtanShifted.lo = N3.frac (23256760020419770400193634732713803257539759847325273145258067330679689481162974479087813692232266906297867849950407869082962216232406106245477862353299) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c460ef115eb94b8c
  have hBridge24 : q11EdgeS002G018082P02AtanShifted.hi = N3.frac (23256760020653763916671626187752346327449109359664914488538747876501771987041786886824858244625695058214427925241705335865922859751855790296979565565549) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c762cf4d9a755924
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (23256760020653763916671626187752346327449109359664914488538747876501771987041786886824858244625695058214427925241705335865922859751855790296979565565549 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7225998110662182214648419936316166754718742143715496686878452847065566343642305906589658430155597566277956226634956355579810691786482997035317205390016013298923744007 : Int) * 100000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G018082P02AtanShifted.hi) = N3.frac (7225998110662182214648419936316166754718742143715496686878452847065566343642305906589658430155597566277956226634956355579810691786482997035317205390016013298923744007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (23256760020419770400193634732713803257539759847325273145258067330679689481162974479087813692232266906297867849950407869082962216232406106245477862353299 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7225998110666645286810245847446198014604553484808335842896407501203309154110104425897562852322006576705733302068418852994998771994646547697209431981914449237627622649 : Int) * 200000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G018082P02AtanShifted.lo) = N3.frac (7225998110666645286810245847446198014604553484808335842896407501203309154110104425897562852322006576705733302068418852994998771994646547697209431981914449237627622649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G018082P02AtanPositive.lo = N3.frac (7225998110662182214648419936316166754718742143715496686878452847065566343642305906589658430155597566277956226634956355579810691786482997035317205390016013298923744007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_219d34e10a3e8c12
  have hBridge46 : q11EdgeS002G018082P02AtanPositive.hi = N3.frac (7225998110666645286810245847446198014604553484808335842896407501203309154110104425897562852322006576705733302068418852994998771994646547697209431981914449237627622649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_725b8f45fcf36825
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7225998110662182214648419936316166754718742143715496686878452847065566343642305906589658430155597566277956226634956355579810691786482997035317205390016013298923744007 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7225998110662182214648419936316166754718742143715496686878452847065566343642305906589658430155597566277956226634956355579810691786482997035317205390016013298923744007 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G018082P02AtanShifted.hi) = q11EdgeS002G018082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7225998110666645286810245847446198014604553484808335842896407501203309154110104425897562852322006576705733302068418852994998771994646547697209431981914449237627622649 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7225998110666645286810245847446198014604553484808335842896407501203309154110104425897562852322006576705733302068418852994998771994646547697209431981914449237627622649 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G018082P02AtanShifted.lo) = q11EdgeS002G018082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G018082P02AtanValue_exact : atanI q11EdgeS002G018082P02AtanArgument = q11EdgeS002G018082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G018082P02AtanArgument q11EdgeS002G018082P02AtanMagnitude q11EdgeS002G018082P02AtanPositive q11EdgeS002G018082P02AtanValue
    q11EdgeS002G018082P02AtanMagnitude_exact q11EdgeS002G018082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082P02AtanArgument = N3.frac (148646465800748153821) (13541882081250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13541882081250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13541882081249999999 rfl
  have hInt7 : (0 : Int) * 13541882081250000000 ≤ (148646465800748153821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148646465800748153821 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G018082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G018082P02AtanPositive.lo = N3.frac (7225998110662182214648419936316166754718742143715496686878452847065566343642305906589658430155597566277956226634956355579810691786482997035317205390016013298923744007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_219d34e10a3e8c12
  have hBridge10 : q11EdgeS002G018082P02AtanPositive.hi = N3.frac (7225998110666645286810245847446198014604553484808335842896407501203309154110104425897562852322006576705733302068418852994998771994646547697209431981914449237627622649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_725b8f45fcf36825
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1627217656559 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7225998110662182214648419936316166754718742143715496686878452847065566343642305906589658430155597566277956226634956355579810691786482997035317205390016013298923744007 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4139013592242155904172617644981451825242138529911067082427541464773064079657063251038045940473450639664093812366871283701332131242389179975158895405709442032894738432 rfl
  have hInt13 : (7225998110662182214648419936316166754718742143715496686878452847065566343642305906589658430155597566277956226634956355579810691786482997035317205390016013298923744007 : Int) * 1099511627776 < ((1627217656559 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 743596249736450695222661772241922349842778252600864358213108717390993905590726414181370323849292271478072997090203762421079468218497653761710582994290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS002G018082P02AtanPositive.lo) = N3.frac (1627217656559) 1099511627776 := root129_rdn_cert (1627217656559 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1627217656561 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7225998110666645286810245847446198014604553484808335842896407501203309154110104425897562852322006576705733302068418852994998771994646547697209431981914449237627622649 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4163603487794508139692324382570597181586360918050483694931582538499208089845829745435697080189238023625018315733434812449275043670466618577571570038469607343075098623 rfl
  have hInt17 : (7225998110666645286810245847446198014604553484808335842896407501203309154110104425897562852322006576705733302068418852994998771994646547697209431981914449237627622649 : Int) * 1099511627776 ≤ (1627217656561 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 719006354184098459702955034652776993498555864461447745709067643664849895401959919783719184133504887517148493723640233673136555790420215159297908361530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS002G018082P02AtanPositive.hi) = N3.frac (1627217656561) 1099511627776 := root129_rup_cert (1627217656561 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G018082P02AtanValue.lo = N3.frac (1627217656559) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G018082P02AtanValue.hi = N3.frac (1627217656561) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1627217656559 : Int) * 1099511627776 = (1627217656559 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G018082P02AtanPositive.lo) = q11EdgeS002G018082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1627217656561 : Int) * 1099511627776 = (1627217656561 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G018082P02AtanPositive.hi) = q11EdgeS002G018082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G018082P02 : EV := ⟨⟨((-464890528077 : Rat) / 1099511627776), ((-232445264037 : Rat) / 549755813888)⟩, ⟨((705534884621 : Rat) / 1099511627776), ((352767442311 : Rat) / 549755813888)⟩, ⟨((1627217656559 : Rat) / 1099511627776), ((1627217656561 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G018082P02AtU_exact : edge q11EdgeS002G018082P02U q11EdgeS002G018082Y = q11EdgeS002G018082P02 := by
  refine q11Edge082_exact q11EdgeS002G018082P02U q11EdgeS002G018082Y q11EdgeS002G018082P02LogArgument q11EdgeS002G018082P02AtanArgument q11EdgeS002G018082P02LogValue q11EdgeS002G018082P02AtanValue q11EdgeS002G018082P02
    q11EdgeS002G018082P02LogArgument_exact q11EdgeS002G018082P02AtanArgument_exact q11EdgeS002G018082P02LogValue_exact q11EdgeS002G018082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082P02U = N3.frac (148646465800748153821) (78572607196634645000) := rfl
  have hBridge5 : q11EdgeS002G018082Y = N3.frac (2708376416250000) (15714521439326929) := rfl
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
  have hInt17 : 0 < (78572607196634645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78572607196634644999 rfl
  have hInt18 : (0 : Int) * 78572607196634645000 ≤ (148646465800748153821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148646465800748153821 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G018082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15714521439326929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15714521439326928 rfl
  have hInt22 : (0 : Int) * 15714521439326929 ≤ (2708376416250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2708376416250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G018082P02LogValue.lo = N3.frac (705534884621) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G018082P02LogValue.hi = N3.frac (352767442311) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (705534884621 : Int) * (1099511627776 : Int) = (705534884621 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P02LogValue.lo) = N3.frac (705534884621) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (352767442311 : Int) * (549755813888 : Int) = (352767442311 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P02LogValue.hi) = N3.frac (352767442311) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G018082P02AtanValue.lo = N3.frac (1627217656559) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G018082P02AtanValue.hi = N3.frac (1627217656561) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((705534884621 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-393976743155 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P02LogValue.lo) - (1 : Rat)) = N3.frac (-393976743155) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (17278299047475202126621179904000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (148646465800748153821 : Int) * (-393976743155 : Int) * (17278299047475202126621179904000 : Int) = (-11712650095535969360955309769051 : Int) * 78572607196634645000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G018082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P02LogValue.lo) - (1 : Rat))) = N3.frac (-11712650095535969360955309769051) (17278299047475202126621179904000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1079893690467200132913823744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2708376416250000 : Int) * (1627217656559 : Int) * (1079893690467200132913823744 : Int) = (275444870320624232917734375 : Int) * 15714521439326929 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G018082Y * q11EdgeS002G018082P02AtanValue.lo) = N3.frac (275444870320624232917734375) (1079893690467200132913823744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (17278299047475202126621179904000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1079893690467200132913823744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (17278299047475202126621179904000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-11712650095535969360955309769051 : Int) * 1079893690467200132913823744 + (275444870320624232917734375 : Int) * 17278299047475202126621179904000) * (17278299047475202126621179904000 : Int) = (-7305532170405981634271559769051 : Int) * 17278299047475202126621179904000 * 1079893690467200132913823744 := rfl
  have hBridge57 : ((q11EdgeS002G018082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082P02AtanValue.lo)) = N3.frac (-7305532170405981634271559769051) (17278299047475202126621179904000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((352767442311 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-196988371577 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P02LogValue.hi) - (1 : Rat)) = N3.frac (-196988371577) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (43195747618688005316552949760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (148646465800748153821 : Int) * (-196988371577 : Int) * (43195747618688005316552949760000 : Int) = (-29281625238765600169487900345717 : Int) * 78572607196634645000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G018082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P02LogValue.hi) - (1 : Rat))) = N3.frac (-29281625238765600169487900345717) (43195747618688005316552949760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1079893690467200132913823744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2708376416250000 : Int) * (1627217656561 : Int) * (1079893690467200132913823744 : Int) = (275444870320962779969765625 : Int) * 15714521439326929 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G018082Y * q11EdgeS002G018082P02AtanValue.hi) = N3.frac (275444870320962779969765625) (1079893690467200132913823744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (43195747618688005316552949760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1079893690467200132913823744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (43195747618688005316552949760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-29281625238765600169487900345717 : Int) * 1079893690467200132913823744 + (275444870320962779969765625 : Int) * 43195747618688005316552949760000) * (43195747618688005316552949760000 : Int) = (-18263830425927088970697275345717 : Int) * 43195747618688005316552949760000 * 1079893690467200132913823744 := rfl
  have hBridge77 : ((q11EdgeS002G018082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082P02AtanValue.hi)) = N3.frac (-18263830425927088970697275345717) (43195747618688005316552949760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (17278299047475202126621179904000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-464890528077 : Int) * 17278299047475202126621179904000 ≤ (-7305532170405981634271559769051 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57728742150355611640527847424 rfl
  have hInt80 : (-7305532170405981634271559769051 : Int) * 1099511627776 < ((-464890528077 : Int)+1) * 17278299047475202126621179904000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17220570305324846514980652056575 rfl
  have hBridge81 : (rdn ((q11EdgeS002G018082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082P02AtanValue.lo))) = N3.frac (-464890528077) 1099511627776 := root129_rdn_cert (-464890528077 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (43195747618688005316552949760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-464890528074 : Int)-1) * 43195747618688005316552949760000 < (-18263830425927088970697275345717 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10361542216170771527972692164607 rfl
  have hInt84 : (-18263830425927088970697275345717 : Int) * 1099511627776 ≤ (-464890528074 : Int) * 43195747618688005316552949760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32834205402517233788580257595392 rfl
  have hBridge85 : (rup ((q11EdgeS002G018082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082P02AtanValue.hi))) = N3.frac (-464890528074) 1099511627776 := root129_rup_cert (-464890528074 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G018082P02.g.lo = N3.frac (-464890528077) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-464890528077 : Int) * 1099511627776 = (-464890528077 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G018082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082P02AtanValue.lo))) = q11EdgeS002G018082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G018082P02.g.hi = N3.frac (-232445264037) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-464890528074 : Int) * 549755813888 = (-232445264037 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G018082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082P02AtanValue.hi))) = q11EdgeS002G018082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G018082P02.l.lo = N3.frac (705534884621) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (705534884621 : Int) * 1099511627776 = (705534884621 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P02LogValue.lo) = q11EdgeS002G018082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G018082P02.l.hi = N3.frac (352767442311) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (352767442311 : Int) * 549755813888 = (352767442311 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P02LogValue.hi) = q11EdgeS002G018082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G018082P02.a.lo = N3.frac (1627217656559) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1627217656559 : Int) * 1099511627776 = (1627217656559 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G018082P02AtanValue.lo = q11EdgeS002G018082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G018082P02.a.hi = N3.frac (1627217656561) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1627217656561 : Int) * 1099511627776 = (1627217656561 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G018082P02AtanValue.hi = q11EdgeS002G018082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G018082P02_exact : edge (q11EdgeS002G018082X - pinnedEdge 2) q11EdgeS002G018082Y = q11EdgeS002G018082P02 := by
  rw [q11EdgeS002G018082P02U_exact]
  exact q11EdgeS002G018082P02AtU_exact

end Li2Lean.P0.Q11Data
end
