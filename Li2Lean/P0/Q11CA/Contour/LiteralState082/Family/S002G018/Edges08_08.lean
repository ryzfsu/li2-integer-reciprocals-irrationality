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
def q11EdgeS002G018082P08U : Rat := ((89717010403272170071 : Rat) / 78572607196634645000)
def q11EdgeS002G018082P08LogArgument : Rat := ((8232524526003326624193221073773548145041 : Rat) / 6173654601676642407004213614276025000000)
def q11EdgeS002G018082P08AtanArgument : Rat := ((89717010403272170071 : Rat) / 13541882081250000000)
theorem q11EdgeS002G018082P08U_exact : q11EdgeS002G018082X - pinnedEdge 8 = q11EdgeS002G018082P08U := by
  have hBridge1 : q11EdgeS002G018082X = N3.frac (187932769399065476321) (78572607196634645000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187932769399065476321 : Int) * 32 - (40 : Int) * 78572607196634645000) * (78572607196634645000 : Int) = (89717010403272170071 : Int) * 78572607196634645000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G018082X - pinnedEdge 8) = N3.frac (89717010403272170071) (78572607196634645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G018082P08U = N3.frac (89717010403272170071) (78572607196634645000) := rfl
  have hInt9 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (89717010403272170071 : Int) * 78572607196634645000 = (89717010403272170071 : Int) * 78572607196634645000 := rfl
  have hBridge12 : (q11EdgeS002G018082X - pinnedEdge 8) = q11EdgeS002G018082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G018082P08LogArgument_exact : q11EdgeS002G018082P08U ^ 2 + q11EdgeS002G018082Y ^ 2 = q11EdgeS002G018082P08LogArgument := by
  have hBridge1 : q11EdgeS002G018082P08U = N3.frac (89717010403272170071) (78572607196634645000) := rfl
  have hInt2 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89717010403272170071 : Int) * (89717010403272170071 : Int) * (6173654601676642407004213614276025000000 : Int) = (8049141955700846792591658573773548145041 : Int) * 78572607196634645000 * 78572607196634645000 := rfl
  have hBridge6 : (q11EdgeS002G018082P08U * q11EdgeS002G018082P08U) = N3.frac (8049141955700846792591658573773548145041) (6173654601676642407004213614276025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P08U ^ 2) = (q11EdgeS002G018082P08U * q11EdgeS002G018082P08U) := pow_two q11EdgeS002G018082P08U
  have hBridge8 : (q11EdgeS002G018082P08U ^ 2) = N3.frac (8049141955700846792591658573773548145041) (6173654601676642407004213614276025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((8049141955700846792591658573773548145041 : Int) * 246946184067065696280168544571041 + (7335302812099193264062500000000 : Int) * 6173654601676642407004213614276025000000) * (6173654601676642407004213614276025000000 : Int) = (8232524526003326624193221073773548145041 : Int) * 6173654601676642407004213614276025000000 * 246946184067065696280168544571041 := rfl
  have hBridge21 : ((q11EdgeS002G018082P08U ^ 2) + (q11EdgeS002G018082Y ^ 2)) = N3.frac (8232524526003326624193221073773548145041) (6173654601676642407004213614276025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G018082P08LogArgument = N3.frac (8232524526003326624193221073773548145041) (6173654601676642407004213614276025000000) := rfl
  have hInt23 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8232524526003326624193221073773548145041 : Int) * 6173654601676642407004213614276025000000 = (8232524526003326624193221073773548145041 : Int) * 6173654601676642407004213614276025000000 := rfl
  have hBridge26 : ((q11EdgeS002G018082P08U ^ 2) + (q11EdgeS002G018082Y ^ 2)) = q11EdgeS002G018082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G018082P08AtanArgument_exact : q11EdgeS002G018082P08U / q11EdgeS002G018082Y = q11EdgeS002G018082P08AtanArgument := by
  have hBridge1 : q11EdgeS002G018082P08U = N3.frac (89717010403272170071) (78572607196634645000) := rfl
  have hBridge2 : q11EdgeS002G018082Y = N3.frac (2708376416250000) (15714521439326929) := rfl
  have hInt3 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13541882081250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2708376416250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89717010403272170071 : Int) * 15714521439326929 * (13541882081250000000 : Int) = (89717010403272170071 : Int) * 78572607196634645000 * (2708376416250000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G018082P08U / q11EdgeS002G018082Y) = N3.frac (89717010403272170071) (13541882081250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G018082P08AtanArgument = N3.frac (89717010403272170071) (13541882081250000000) := rfl
  have hInt10 : (13541882081250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (13541882081250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (89717010403272170071 : Int) * 13541882081250000000 = (89717010403272170071 : Int) * 13541882081250000000 := rfl
  have hBridge13 : (q11EdgeS002G018082P08U / q11EdgeS002G018082Y) = q11EdgeS002G018082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G018082P08LogK : Int := 1
def q11EdgeS002G018082P08LogDown : Rat := ((11454616717 : Rat) / 17179869184)
def q11EdgeS002G018082P08LogUp : Rat := ((733095469889 : Rat) / 1099511627776)
def q11EdgeS002G018082P08LogY : Rat := ((-5725252467 : Rat) / 28634485901)
theorem q11EdgeS002G018082P08LogK_exact : logRed q11EdgeS002G018082P08LogArgument = q11EdgeS002G018082P08LogK := by
  have hBridge1 : q11EdgeS002G018082P08LogArgument = N3.frac (8232524526003326624193221073773548145041) (6173654601676642407004213614276025000000) := rfl
  have hInt2 : (6173654601676642407004213614276025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2620682773703956531611072337990216447439 : Int) * 8232524526003326624193221073773548145041 + (3494661849649468530549429575396368951173 : Int) * 6173654601676642407004213614276025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G018082P08LogArgument.num = (8232524526003326624193221073773548145041 : Int) ∧ q11EdgeS002G018082P08LogArgument.den = (6173654601676642407004213614276025000000 : Nat) := N3.canonical hInt2 (-2620682773703956531611072337990216447439) (3494661849649468530549429575396368951173) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 8232524526003326624193221073773548145041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (8232524526003326624193221073773548145041 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 8232524526003326624193221073773548145041 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6173654601676642407004213614276025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6173654601676642407004213614276025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6173654601676642407004213614276025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8232524526003326624193221073773548145041 : Int) * 1 * (6173654601676642407004213614276025000000 : Int) = (8232524526003326624193221073773548145041 : Int) * 6173654601676642407004213614276025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G018082P08LogArgument / pow2z (0 : Int)) = N3.frac (8232524526003326624193221073773548145041) (6173654601676642407004213614276025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (6173654601676642407004213614276025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6173654601676642407004213614276024999999 rfl
  have hInt41 : (4 : Int) * 6173654601676642407004213614276025000000 < (8232524526003326624193221073773548145041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2955171303410244562808764216544435122 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G018082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (132 : Int) - 132 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G018082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G018082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 8232524526003326624193221073773548145041 : Int) - (Nat.log2 6173654601676642407004213614276025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G018082P08LogArgument (0) he hBridge42
theorem q11EdgeS002G018082P08LogDown_exact : rdn (q11EdgeS002G018082P08LogArgument / pow2z q11EdgeS002G018082P08LogK) = q11EdgeS002G018082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G018082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G018082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G018082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P08LogArgument = N3.frac (8232524526003326624193221073773548145041) (6173654601676642407004213614276025000000) := rfl
  have hInt10 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12347309203353284814008427228552050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8232524526003326624193221073773548145041 : Int) * 1 * (12347309203353284814008427228552050000000 : Int) = (8232524526003326624193221073773548145041 : Int) * 6173654601676642407004213614276025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P08LogArgument / pow2z q11EdgeS002G018082P08LogK) = N3.frac (8232524526003326624193221073773548145041) (12347309203353284814008427228552050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12347309203353284814008427228552050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (733095469888 : Int) * 12347309203353284814008427228552050000000 ≤ (8232524526003326624193221073773548145041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7057220163884881662161839149464852258816 rfl
  have hInt18 : (8232524526003326624193221073773548145041 : Int) * 1099511627776 < ((733095469888 : Int)+1) * 12347309203353284814008427228552050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5290089039468403151846588079087197741183 rfl
  have hBridge19 : (rdn (q11EdgeS002G018082P08LogArgument / pow2z q11EdgeS002G018082P08LogK)) = N3.frac (733095469888) 1099511627776 := root129_rdn_cert (733095469888 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G018082P08LogDown = N3.frac (11454616717) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (733095469888 : Int) * 17179869184 = (11454616717 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G018082P08LogArgument / pow2z q11EdgeS002G018082P08LogK)) = q11EdgeS002G018082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G018082P08LogUp_exact : rup (q11EdgeS002G018082P08LogArgument / pow2z q11EdgeS002G018082P08LogK) = q11EdgeS002G018082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G018082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G018082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G018082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P08LogArgument = N3.frac (8232524526003326624193221073773548145041) (6173654601676642407004213614276025000000) := rfl
  have hInt10 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12347309203353284814008427228552050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8232524526003326624193221073773548145041 : Int) * 1 * (12347309203353284814008427228552050000000 : Int) = (8232524526003326624193221073773548145041 : Int) * 6173654601676642407004213614276025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P08LogArgument / pow2z q11EdgeS002G018082P08LogK) = N3.frac (8232524526003326624193221073773548145041) (12347309203353284814008427228552050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12347309203353284814008427228552050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((733095469889 : Int)-1) * 12347309203353284814008427228552050000000 < (8232524526003326624193221073773548145041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7057220163884881662161839149464852258815 rfl
  have hInt18 : (8232524526003326624193221073773548145041 : Int) * 1099511627776 ≤ (733095469889 : Int) * 12347309203353284814008427228552050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5290089039468403151846588079087197741184 rfl
  have hBridge19 : (rup (q11EdgeS002G018082P08LogArgument / pow2z q11EdgeS002G018082P08LogK)) = N3.frac (733095469889) 1099511627776 := root129_rup_cert (733095469889 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G018082P08LogUp = N3.frac (733095469889) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (733095469889 : Int) * 1099511627776 = (733095469889 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G018082P08LogArgument / pow2z q11EdgeS002G018082P08LogK)) = q11EdgeS002G018082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G018082P08LogY_exact : logCoordinate q11EdgeS002G018082P08LogDown = q11EdgeS002G018082P08LogY := by
  have hBridge1 : q11EdgeS002G018082P08LogDown = N3.frac (11454616717) (17179869184) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11454616717 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (-5725252467 : Int) * 17179869184 * 1 := rfl
  have hBridge7 : (q11EdgeS002G018082P08LogDown - (1 : Rat)) = N3.frac (-5725252467) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((11454616717 : Int) * 1 + (1 : Int) * 17179869184) * (17179869184 : Int) = (28634485901 : Int) * 17179869184 * 1 := rfl
  have hBridge13 : (q11EdgeS002G018082P08LogDown + (1 : Rat)) = N3.frac (28634485901) (17179869184) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (28634485901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (28634485901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-5725252467 : Int) * 17179869184 * (28634485901 : Int) = (-5725252467 : Int) * 17179869184 * (28634485901 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G018082P08LogDown - (1 : Rat)) / (q11EdgeS002G018082P08LogDown + (1 : Rat))) = N3.frac (-5725252467) (28634485901) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G018082P08LogDown = ((q11EdgeS002G018082P08LogDown - (1 : Rat)) / (q11EdgeS002G018082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G018082P08LogDown = N3.frac (-5725252467) (28634485901) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G018082P08LogY = N3.frac (-5725252467) (28634485901) := rfl
  have hInt23 : (28634485901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (28634485901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-5725252467 : Int) * 28634485901 = (-5725252467 : Int) * 28634485901 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G018082P08LogDown = q11EdgeS002G018082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G018082P08LogH0 : Rat := ((1878252422775738501469814172891324598258030389925929531968522767242857190963508488291528048432829718399516 : Rat) / 1852950881109337354110241235972951718165612590205952995437107496751488593513495193643296913745196356545005)
def q11EdgeS002G018082P08LogH1 : Rat := ((2315682181497266621466155675129035667107900263117056203838456787544827911737361136197 : Rat) / 6779636063105323977234243898917312909029944723992253327846552262049423986700998508015)
def q11EdgeS002G018082P08LogH2 : Rat := ((567480379704003997259071503287050666117161761283985857421655776 : Rat) / 2756172187398281382346377269648318758775405255786161741845327005)
def q11EdgeS002G018082P08LogH3 : Rat := ((99125551126695856538613758575992473572675 : Rat) / 672291408200606808718410073912201546803601)
def q11EdgeS002G018082P08LogH4 : Rat := ((846752568478022897692 : Rat) / 7379404045331110036209)
def q11EdgeS002G018082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G018082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G018082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G018082P08LogP1 : Rat := ((32778515810889586089 : Rat) / 819933782814567781801)
def q11EdgeS002G018082P08LogP2 : Rat := ((1074431098764738579466076497589742315921 : Rat) / 672291408200606808718410073912201546803601)
def q11EdgeS002G018082P08LogP3 : Rat := ((35218256758571453956595826358929438095908190004347964822969 : Rat) / 551234437479656276469275453929663751755081051157232348369065401)
def q11EdgeS002G018082P08LogP4 : Rat := ((1154402185992803427822218745038474978225506051428710307340050016661864570078241 : Rat) / 451975737540354931815616259927820860601996314932816888523103484136628265780066567201)
def q11EdgeS002G018082P08LogP5 : Rat := ((37839590305690607830863179587024172492755420962410641985392087781962314321775088493833778835189449 : Rat) / 370590176221867470822048247194590343633122518041190599087421499350297718702699038728659382749039271309001)
def q11EdgeS002G018082P08LogP6 : Rat := ((1240325609112663894901860160304431458328876145235874319797923837425723695321994705402176195572159230321775847509974961 : Rat) / 303859405063513084256184948846045281116483344107003592564671488438095376928365731825162386856104391123284045265792366215290801)
theorem q11EdgeS002G018082P08LogH6_exact : hsum (q11EdgeS002G018082P08LogY ^ 2) 6 0 = q11EdgeS002G018082P08LogH6 := by
  have hBridge1 : q11EdgeS002G018082P08LogY = N3.frac (-5725252467) (28634485901) := rfl
  have hInt2 : (28634485901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (28634485901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (819933782814567781801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-5725252467 : Int) * (-5725252467 : Int) * (819933782814567781801 : Int) = (32778515810889586089 : Int) * 28634485901 * 28634485901 := rfl
  have hBridge6 : (q11EdgeS002G018082P08LogY * q11EdgeS002G018082P08LogY) = N3.frac (32778515810889586089) (819933782814567781801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P08LogY ^ 2) = (q11EdgeS002G018082P08LogY * q11EdgeS002G018082P08LogY) := pow_two q11EdgeS002G018082P08LogY
  have hBridge8 : (q11EdgeS002G018082P08LogY ^ 2) = N3.frac (32778515810889586089) (819933782814567781801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G018082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G018082P08LogH5_exact : hsum (q11EdgeS002G018082P08LogY ^ 2) 5 1 = q11EdgeS002G018082P08LogH5 := by
  have hBridge1 : q11EdgeS002G018082P08LogY = N3.frac (-5725252467) (28634485901) := rfl
  have hInt2 : (28634485901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (28634485901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (819933782814567781801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-5725252467 : Int) * (-5725252467 : Int) * (819933782814567781801 : Int) = (32778515810889586089 : Int) * 28634485901 * 28634485901 := rfl
  have hBridge6 : (q11EdgeS002G018082P08LogY * q11EdgeS002G018082P08LogY) = N3.frac (32778515810889586089) (819933782814567781801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P08LogY ^ 2) = (q11EdgeS002G018082P08LogY * q11EdgeS002G018082P08LogY) := pow_two q11EdgeS002G018082P08LogY
  have hBridge8 : (q11EdgeS002G018082P08LogY ^ 2) = N3.frac (32778515810889586089) (819933782814567781801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (819933782814567781801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32778515810889586089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 819933782814567781801 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G018082P08LogY ^ 2) * q11EdgeS002G018082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G018082P08LogY ^ 2) * q11EdgeS002G018082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G018082P08LogY ^ 2) * q11EdgeS002G018082P08LogH6)) = q11EdgeS002G018082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082P08LogY ^ 2) 5 0 q11EdgeS002G018082P08LogH6 q11EdgeS002G018082P08LogH5 q11EdgeS002G018082P08LogH6_exact hBridge32
theorem q11EdgeS002G018082P08LogH4_exact : hsum (q11EdgeS002G018082P08LogY ^ 2) 4 2 = q11EdgeS002G018082P08LogH4 := by
  have hBridge1 : q11EdgeS002G018082P08LogY = N3.frac (-5725252467) (28634485901) := rfl
  have hInt2 : (28634485901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (28634485901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (819933782814567781801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-5725252467 : Int) * (-5725252467 : Int) * (819933782814567781801 : Int) = (32778515810889586089 : Int) * 28634485901 * 28634485901 := rfl
  have hBridge6 : (q11EdgeS002G018082P08LogY * q11EdgeS002G018082P08LogY) = N3.frac (32778515810889586089) (819933782814567781801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P08LogY ^ 2) = (q11EdgeS002G018082P08LogY * q11EdgeS002G018082P08LogY) := pow_two q11EdgeS002G018082P08LogY
  have hBridge8 : (q11EdgeS002G018082P08LogY ^ 2) = N3.frac (32778515810889586089) (819933782814567781801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P08LogH4 = N3.frac (846752568478022897692) (7379404045331110036209) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (819933782814567781801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (819933782814567781801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32778515810889586089 : Int) * (1 : Int) * (819933782814567781801 : Int) = (2979865073717235099 : Int) * 819933782814567781801 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G018082P08LogY ^ 2) * q11EdgeS002G018082P08LogH5) = N3.frac (2979865073717235099) (819933782814567781801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (819933782814567781801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7379404045331110036209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 819933782814567781801 + (2979865073717235099 : Int) * 9) * (7379404045331110036209 : Int) = (846752568478022897692 : Int) * 9 * 819933782814567781801 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G018082P08LogY ^ 2) * q11EdgeS002G018082P08LogH5)) = N3.frac (846752568478022897692) (7379404045331110036209) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7379404045331110036209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7379404045331110036209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (846752568478022897692 : Int) * 7379404045331110036209 = (846752568478022897692 : Int) * 7379404045331110036209 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G018082P08LogY ^ 2) * q11EdgeS002G018082P08LogH5)) = q11EdgeS002G018082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082P08LogY ^ 2) 4 1 q11EdgeS002G018082P08LogH5 q11EdgeS002G018082P08LogH4 q11EdgeS002G018082P08LogH5_exact hBridge32
theorem q11EdgeS002G018082P08LogH3_exact : hsum (q11EdgeS002G018082P08LogY ^ 2) 3 3 = q11EdgeS002G018082P08LogH3 := by
  have hBridge1 : q11EdgeS002G018082P08LogY = N3.frac (-5725252467) (28634485901) := rfl
  have hInt2 : (28634485901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (28634485901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (819933782814567781801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-5725252467 : Int) * (-5725252467 : Int) * (819933782814567781801 : Int) = (32778515810889586089 : Int) * 28634485901 * 28634485901 := rfl
  have hBridge6 : (q11EdgeS002G018082P08LogY * q11EdgeS002G018082P08LogY) = N3.frac (32778515810889586089) (819933782814567781801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P08LogY ^ 2) = (q11EdgeS002G018082P08LogY * q11EdgeS002G018082P08LogY) := pow_two q11EdgeS002G018082P08LogY
  have hBridge8 : (q11EdgeS002G018082P08LogY ^ 2) = N3.frac (32778515810889586089) (819933782814567781801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P08LogH3 = N3.frac (99125551126695856538613758575992473572675) (672291408200606808718410073912201546803601) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082P08LogH4 = N3.frac (846752568478022897692) (7379404045331110036209) := rfl
  have hInt19 : (819933782814567781801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7379404045331110036209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (672291408200606808718410073912201546803601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32778515810889586089 : Int) * (846752568478022897692 : Int) * (672291408200606808718410073912201546803601 : Int) = (3083921383752026721698033731392252600732 : Int) * 819933782814567781801 * 7379404045331110036209 := rfl
  have hBridge23 : ((q11EdgeS002G018082P08LogY ^ 2) * q11EdgeS002G018082P08LogH4) = N3.frac (3083921383752026721698033731392252600732) (672291408200606808718410073912201546803601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (672291408200606808718410073912201546803601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (672291408200606808718410073912201546803601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 672291408200606808718410073912201546803601 + (3083921383752026721698033731392252600732 : Int) * 7) * (672291408200606808718410073912201546803601 : Int) = (99125551126695856538613758575992473572675 : Int) * 7 * 672291408200606808718410073912201546803601 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G018082P08LogY ^ 2) * q11EdgeS002G018082P08LogH4)) = N3.frac (99125551126695856538613758575992473572675) (672291408200606808718410073912201546803601) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (672291408200606808718410073912201546803601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (672291408200606808718410073912201546803601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (99125551126695856538613758575992473572675 : Int) * 672291408200606808718410073912201546803601 = (99125551126695856538613758575992473572675 : Int) * 672291408200606808718410073912201546803601 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G018082P08LogY ^ 2) * q11EdgeS002G018082P08LogH4)) = q11EdgeS002G018082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082P08LogY ^ 2) 3 2 q11EdgeS002G018082P08LogH4 q11EdgeS002G018082P08LogH3 q11EdgeS002G018082P08LogH4_exact hBridge32
theorem q11EdgeS002G018082P08LogH2_exact : hsum (q11EdgeS002G018082P08LogY ^ 2) 2 4 = q11EdgeS002G018082P08LogH2 := by
  have hBridge1 : q11EdgeS002G018082P08LogY = N3.frac (-5725252467) (28634485901) := rfl
  have hInt2 : (28634485901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (28634485901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (819933782814567781801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-5725252467 : Int) * (-5725252467 : Int) * (819933782814567781801 : Int) = (32778515810889586089 : Int) * 28634485901 * 28634485901 := rfl
  have hBridge6 : (q11EdgeS002G018082P08LogY * q11EdgeS002G018082P08LogY) = N3.frac (32778515810889586089) (819933782814567781801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P08LogY ^ 2) = (q11EdgeS002G018082P08LogY * q11EdgeS002G018082P08LogY) := pow_two q11EdgeS002G018082P08LogY
  have hBridge8 : (q11EdgeS002G018082P08LogY ^ 2) = N3.frac (32778515810889586089) (819933782814567781801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P08LogH2 = N3.frac (567480379704003997259071503287050666117161761283985857421655776) (2756172187398281382346377269648318758775405255786161741845327005) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082P08LogH3 = N3.frac (99125551126695856538613758575992473572675) (672291408200606808718410073912201546803601) := rfl
  have hInt19 : (819933782814567781801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (672291408200606808718410073912201546803601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (551234437479656276469275453929663751755081051157232348369065401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32778515810889586089 : Int) * (99125551126695856538613758575992473572675 : Int) * (551234437479656276469275453929663751755081051157232348369065401 : Int) = (3249188444869544157959209871477382872416142025350701810518075 : Int) * 819933782814567781801 * 672291408200606808718410073912201546803601 := rfl
  have hBridge23 : ((q11EdgeS002G018082P08LogY ^ 2) * q11EdgeS002G018082P08LogH3) = N3.frac (3249188444869544157959209871477382872416142025350701810518075) (551234437479656276469275453929663751755081051157232348369065401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (551234437479656276469275453929663751755081051157232348369065401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2756172187398281382346377269648318758775405255786161741845327005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 551234437479656276469275453929663751755081051157232348369065401 + (3249188444869544157959209871477382872416142025350701810518075 : Int) * 5) * (2756172187398281382346377269648318758775405255786161741845327005 : Int) = (567480379704003997259071503287050666117161761283985857421655776 : Int) * 5 * 551234437479656276469275453929663751755081051157232348369065401 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G018082P08LogY ^ 2) * q11EdgeS002G018082P08LogH3)) = N3.frac (567480379704003997259071503287050666117161761283985857421655776) (2756172187398281382346377269648318758775405255786161741845327005) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2756172187398281382346377269648318758775405255786161741845327005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2756172187398281382346377269648318758775405255786161741845327005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (567480379704003997259071503287050666117161761283985857421655776 : Int) * 2756172187398281382346377269648318758775405255786161741845327005 = (567480379704003997259071503287050666117161761283985857421655776 : Int) * 2756172187398281382346377269648318758775405255786161741845327005 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G018082P08LogY ^ 2) * q11EdgeS002G018082P08LogH3)) = q11EdgeS002G018082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082P08LogY ^ 2) 2 3 q11EdgeS002G018082P08LogH3 q11EdgeS002G018082P08LogH2 q11EdgeS002G018082P08LogH3_exact hBridge32
theorem q11EdgeS002G018082P08LogH1_exact : hsum (q11EdgeS002G018082P08LogY ^ 2) 1 5 = q11EdgeS002G018082P08LogH1 := by
  have hBridge1 : q11EdgeS002G018082P08LogY = N3.frac (-5725252467) (28634485901) := rfl
  have hInt2 : (28634485901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (28634485901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (819933782814567781801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-5725252467 : Int) * (-5725252467 : Int) * (819933782814567781801 : Int) = (32778515810889586089 : Int) * 28634485901 * 28634485901 := rfl
  have hBridge6 : (q11EdgeS002G018082P08LogY * q11EdgeS002G018082P08LogY) = N3.frac (32778515810889586089) (819933782814567781801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P08LogY ^ 2) = (q11EdgeS002G018082P08LogY * q11EdgeS002G018082P08LogY) := pow_two q11EdgeS002G018082P08LogY
  have hBridge8 : (q11EdgeS002G018082P08LogY ^ 2) = N3.frac (32778515810889586089) (819933782814567781801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P08LogH1 = N3.frac (2315682181497266621466155675129035667107900263117056203838456787544827911737361136197) (6779636063105323977234243898917312909029944723992253327846552262049423986700998508015) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082P08LogH2 = N3.frac (567480379704003997259071503287050666117161761283985857421655776) (2756172187398281382346377269648318758775405255786161741845327005) := rfl
  have hInt19 : (819933782814567781801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2756172187398281382346377269648318758775405255786161741845327005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2259878687701774659078081299639104303009981574664084442615517420683141328900332836005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32778515810889586089 : Int) * (567480379704003997259071503287050666117161761283985857421655776 : Int) * (2259878687701774659078081299639104303009981574664084442615517420683141328900332836005 : Int) = (18601164598497320796024791829977121365972896150990587074313122287228860945676100064 : Int) * 819933782814567781801 * 2756172187398281382346377269648318758775405255786161741845327005 := rfl
  have hBridge23 : ((q11EdgeS002G018082P08LogY ^ 2) * q11EdgeS002G018082P08LogH2) = N3.frac (18601164598497320796024791829977121365972896150990587074313122287228860945676100064) (2259878687701774659078081299639104303009981574664084442615517420683141328900332836005) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2259878687701774659078081299639104303009981574664084442615517420683141328900332836005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6779636063105323977234243898917312909029944723992253327846552262049423986700998508015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2259878687701774659078081299639104303009981574664084442615517420683141328900332836005 + (18601164598497320796024791829977121365972896150990587074313122287228860945676100064 : Int) * 3) * (6779636063105323977234243898917312909029944723992253327846552262049423986700998508015 : Int) = (2315682181497266621466155675129035667107900263117056203838456787544827911737361136197 : Int) * 3 * 2259878687701774659078081299639104303009981574664084442615517420683141328900332836005 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G018082P08LogY ^ 2) * q11EdgeS002G018082P08LogH2)) = N3.frac (2315682181497266621466155675129035667107900263117056203838456787544827911737361136197) (6779636063105323977234243898917312909029944723992253327846552262049423986700998508015) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6779636063105323977234243898917312909029944723992253327846552262049423986700998508015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6779636063105323977234243898917312909029944723992253327846552262049423986700998508015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2315682181497266621466155675129035667107900263117056203838456787544827911737361136197 : Int) * 6779636063105323977234243898917312909029944723992253327846552262049423986700998508015 = (2315682181497266621466155675129035667107900263117056203838456787544827911737361136197 : Int) * 6779636063105323977234243898917312909029944723992253327846552262049423986700998508015 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G018082P08LogY ^ 2) * q11EdgeS002G018082P08LogH2)) = q11EdgeS002G018082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082P08LogY ^ 2) 1 4 q11EdgeS002G018082P08LogH2 q11EdgeS002G018082P08LogH1 q11EdgeS002G018082P08LogH2_exact hBridge32
theorem q11EdgeS002G018082P08LogH0_exact : hsum (q11EdgeS002G018082P08LogY ^ 2) 0 6 = q11EdgeS002G018082P08LogH0 := by
  have hBridge1 : q11EdgeS002G018082P08LogY = N3.frac (-5725252467) (28634485901) := rfl
  have hInt2 : (28634485901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (28634485901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (819933782814567781801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-5725252467 : Int) * (-5725252467 : Int) * (819933782814567781801 : Int) = (32778515810889586089 : Int) * 28634485901 * 28634485901 := rfl
  have hBridge6 : (q11EdgeS002G018082P08LogY * q11EdgeS002G018082P08LogY) = N3.frac (32778515810889586089) (819933782814567781801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P08LogY ^ 2) = (q11EdgeS002G018082P08LogY * q11EdgeS002G018082P08LogY) := pow_two q11EdgeS002G018082P08LogY
  have hBridge8 : (q11EdgeS002G018082P08LogY ^ 2) = N3.frac (32778515810889586089) (819933782814567781801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P08LogH0 = N3.frac (1878252422775738501469814172891324598258030389925929531968522767242857190963508488291528048432829718399516) (1852950881109337354110241235972951718165612590205952995437107496751488593513495193643296913745196356545005) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082P08LogH1 = N3.frac (2315682181497266621466155675129035667107900263117056203838456787544827911737361136197) (6779636063105323977234243898917312909029944723992253327846552262049423986700998508015) := rfl
  have hInt19 : (819933782814567781801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6779636063105323977234243898917312909029944723992253327846552262049423986700998508015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1852950881109337354110241235972951718165612590205952995437107496751488593513495193643296913745196356545005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32778515810889586089 : Int) * (2315682181497266621466155675129035667107900263117056203838456787544827911737361136197 : Int) * (1852950881109337354110241235972951718165612590205952995437107496751488593513495193643296913745196356545005 : Int) = (25301541666401147359572936918372880092417799719976536531415270491368597450013294648231134687633361854511 : Int) * 819933782814567781801 * 6779636063105323977234243898917312909029944723992253327846552262049423986700998508015 := rfl
  have hBridge23 : ((q11EdgeS002G018082P08LogY ^ 2) * q11EdgeS002G018082P08LogH1) = N3.frac (25301541666401147359572936918372880092417799719976536531415270491368597450013294648231134687633361854511) (1852950881109337354110241235972951718165612590205952995437107496751488593513495193643296913745196356545005) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1852950881109337354110241235972951718165612590205952995437107496751488593513495193643296913745196356545005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1852950881109337354110241235972951718165612590205952995437107496751488593513495193643296913745196356545005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1852950881109337354110241235972951718165612590205952995437107496751488593513495193643296913745196356545005 + (25301541666401147359572936918372880092417799719976536531415270491368597450013294648231134687633361854511 : Int) * 1) * (1852950881109337354110241235972951718165612590205952995437107496751488593513495193643296913745196356545005 : Int) = (1878252422775738501469814172891324598258030389925929531968522767242857190963508488291528048432829718399516 : Int) * 1 * 1852950881109337354110241235972951718165612590205952995437107496751488593513495193643296913745196356545005 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G018082P08LogY ^ 2) * q11EdgeS002G018082P08LogH1)) = N3.frac (1878252422775738501469814172891324598258030389925929531968522767242857190963508488291528048432829718399516) (1852950881109337354110241235972951718165612590205952995437107496751488593513495193643296913745196356545005) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1852950881109337354110241235972951718165612590205952995437107496751488593513495193643296913745196356545005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1852950881109337354110241235972951718165612590205952995437107496751488593513495193643296913745196356545005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1878252422775738501469814172891324598258030389925929531968522767242857190963508488291528048432829718399516 : Int) * 1852950881109337354110241235972951718165612590205952995437107496751488593513495193643296913745196356545005 = (1878252422775738501469814172891324598258030389925929531968522767242857190963508488291528048432829718399516 : Int) * 1852950881109337354110241235972951718165612590205952995437107496751488593513495193643296913745196356545005 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G018082P08LogY ^ 2) * q11EdgeS002G018082P08LogH1)) = q11EdgeS002G018082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082P08LogY ^ 2) 0 5 q11EdgeS002G018082P08LogH1 q11EdgeS002G018082P08LogH0 q11EdgeS002G018082P08LogH1_exact hBridge32
theorem q11EdgeS002G018082P08LogP0_exact : (q11EdgeS002G018082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G018082P08LogP0 := by
  have hBridge1 : q11EdgeS002G018082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G018082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G018082P08LogP1_exact : (q11EdgeS002G018082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G018082P08LogP1 := by
  have hBridge1 : q11EdgeS002G018082P08LogP1 = N3.frac (32778515810889586089) (819933782814567781801) := rfl
  have hBridge2 : q11EdgeS002G018082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G018082P08LogY = N3.frac (-5725252467) (28634485901) := rfl
  have hInt4 : (28634485901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28634485901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (819933782814567781801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-5725252467 : Int) * (-5725252467 : Int) * (819933782814567781801 : Int) = (32778515810889586089 : Int) * 28634485901 * 28634485901 := rfl
  have hBridge8 : (q11EdgeS002G018082P08LogY * q11EdgeS002G018082P08LogY) = N3.frac (32778515810889586089) (819933782814567781801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P08LogY ^ 2) = (q11EdgeS002G018082P08LogY * q11EdgeS002G018082P08LogY) := pow_two q11EdgeS002G018082P08LogY
  have hBridge10 : (q11EdgeS002G018082P08LogY ^ 2) = N3.frac (32778515810889586089) (819933782814567781801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (819933782814567781801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (819933782814567781801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (32778515810889586089 : Int) * (819933782814567781801 : Int) = (32778515810889586089 : Int) * 1 * 819933782814567781801 := rfl
  have hBridge15 : (q11EdgeS002G018082P08LogP0 * (q11EdgeS002G018082P08LogY ^ 2)) = N3.frac (32778515810889586089) (819933782814567781801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (819933782814567781801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (819933782814567781801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32778515810889586089 : Int) * 819933782814567781801 = (32778515810889586089 : Int) * 819933782814567781801 := rfl
  have hBridge19 : (q11EdgeS002G018082P08LogP0 * (q11EdgeS002G018082P08LogY ^ 2)) = q11EdgeS002G018082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P08LogY ^ 2) 0 q11EdgeS002G018082P08LogP0 q11EdgeS002G018082P08LogP1 q11EdgeS002G018082P08LogP0_exact hBridge19
theorem q11EdgeS002G018082P08LogP2_exact : (q11EdgeS002G018082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G018082P08LogP2 := by
  have hBridge1 : q11EdgeS002G018082P08LogP2 = N3.frac (1074431098764738579466076497589742315921) (672291408200606808718410073912201546803601) := rfl
  have hBridge2 : q11EdgeS002G018082P08LogP1 = N3.frac (32778515810889586089) (819933782814567781801) := rfl
  have hBridge3 : q11EdgeS002G018082P08LogY = N3.frac (-5725252467) (28634485901) := rfl
  have hInt4 : (28634485901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28634485901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (819933782814567781801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-5725252467 : Int) * (-5725252467 : Int) * (819933782814567781801 : Int) = (32778515810889586089 : Int) * 28634485901 * 28634485901 := rfl
  have hBridge8 : (q11EdgeS002G018082P08LogY * q11EdgeS002G018082P08LogY) = N3.frac (32778515810889586089) (819933782814567781801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P08LogY ^ 2) = (q11EdgeS002G018082P08LogY * q11EdgeS002G018082P08LogY) := pow_two q11EdgeS002G018082P08LogY
  have hBridge10 : (q11EdgeS002G018082P08LogY ^ 2) = N3.frac (32778515810889586089) (819933782814567781801) := hBridge9.trans hBridge8
  have hInt11 : (819933782814567781801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (819933782814567781801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (672291408200606808718410073912201546803601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32778515810889586089 : Int) * (32778515810889586089 : Int) * (672291408200606808718410073912201546803601 : Int) = (1074431098764738579466076497589742315921 : Int) * 819933782814567781801 * 819933782814567781801 := rfl
  have hBridge15 : (q11EdgeS002G018082P08LogP1 * (q11EdgeS002G018082P08LogY ^ 2)) = N3.frac (1074431098764738579466076497589742315921) (672291408200606808718410073912201546803601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (672291408200606808718410073912201546803601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (672291408200606808718410073912201546803601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1074431098764738579466076497589742315921 : Int) * 672291408200606808718410073912201546803601 = (1074431098764738579466076497589742315921 : Int) * 672291408200606808718410073912201546803601 := rfl
  have hBridge19 : (q11EdgeS002G018082P08LogP1 * (q11EdgeS002G018082P08LogY ^ 2)) = q11EdgeS002G018082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P08LogY ^ 2) 1 q11EdgeS002G018082P08LogP1 q11EdgeS002G018082P08LogP2 q11EdgeS002G018082P08LogP1_exact hBridge19
theorem q11EdgeS002G018082P08LogP3_exact : (q11EdgeS002G018082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G018082P08LogP3 := by
  have hBridge1 : q11EdgeS002G018082P08LogP3 = N3.frac (35218256758571453956595826358929438095908190004347964822969) (551234437479656276469275453929663751755081051157232348369065401) := rfl
  have hBridge2 : q11EdgeS002G018082P08LogP2 = N3.frac (1074431098764738579466076497589742315921) (672291408200606808718410073912201546803601) := rfl
  have hBridge3 : q11EdgeS002G018082P08LogY = N3.frac (-5725252467) (28634485901) := rfl
  have hInt4 : (28634485901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28634485901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (819933782814567781801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-5725252467 : Int) * (-5725252467 : Int) * (819933782814567781801 : Int) = (32778515810889586089 : Int) * 28634485901 * 28634485901 := rfl
  have hBridge8 : (q11EdgeS002G018082P08LogY * q11EdgeS002G018082P08LogY) = N3.frac (32778515810889586089) (819933782814567781801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P08LogY ^ 2) = (q11EdgeS002G018082P08LogY * q11EdgeS002G018082P08LogY) := pow_two q11EdgeS002G018082P08LogY
  have hBridge10 : (q11EdgeS002G018082P08LogY ^ 2) = N3.frac (32778515810889586089) (819933782814567781801) := hBridge9.trans hBridge8
  have hInt11 : (672291408200606808718410073912201546803601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (819933782814567781801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (551234437479656276469275453929663751755081051157232348369065401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1074431098764738579466076497589742315921 : Int) * (32778515810889586089 : Int) * (551234437479656276469275453929663751755081051157232348369065401 : Int) = (35218256758571453956595826358929438095908190004347964822969 : Int) * 672291408200606808718410073912201546803601 * 819933782814567781801 := rfl
  have hBridge15 : (q11EdgeS002G018082P08LogP2 * (q11EdgeS002G018082P08LogY ^ 2)) = N3.frac (35218256758571453956595826358929438095908190004347964822969) (551234437479656276469275453929663751755081051157232348369065401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (551234437479656276469275453929663751755081051157232348369065401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (551234437479656276469275453929663751755081051157232348369065401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35218256758571453956595826358929438095908190004347964822969 : Int) * 551234437479656276469275453929663751755081051157232348369065401 = (35218256758571453956595826358929438095908190004347964822969 : Int) * 551234437479656276469275453929663751755081051157232348369065401 := rfl
  have hBridge19 : (q11EdgeS002G018082P08LogP2 * (q11EdgeS002G018082P08LogY ^ 2)) = q11EdgeS002G018082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P08LogY ^ 2) 2 q11EdgeS002G018082P08LogP2 q11EdgeS002G018082P08LogP3 q11EdgeS002G018082P08LogP2_exact hBridge19
theorem q11EdgeS002G018082P08LogP4_exact : (q11EdgeS002G018082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G018082P08LogP4 := by
  have hBridge1 : q11EdgeS002G018082P08LogP4 = N3.frac (1154402185992803427822218745038474978225506051428710307340050016661864570078241) (451975737540354931815616259927820860601996314932816888523103484136628265780066567201) := rfl
  have hBridge2 : q11EdgeS002G018082P08LogP3 = N3.frac (35218256758571453956595826358929438095908190004347964822969) (551234437479656276469275453929663751755081051157232348369065401) := rfl
  have hBridge3 : q11EdgeS002G018082P08LogY = N3.frac (-5725252467) (28634485901) := rfl
  have hInt4 : (28634485901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28634485901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (819933782814567781801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-5725252467 : Int) * (-5725252467 : Int) * (819933782814567781801 : Int) = (32778515810889586089 : Int) * 28634485901 * 28634485901 := rfl
  have hBridge8 : (q11EdgeS002G018082P08LogY * q11EdgeS002G018082P08LogY) = N3.frac (32778515810889586089) (819933782814567781801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P08LogY ^ 2) = (q11EdgeS002G018082P08LogY * q11EdgeS002G018082P08LogY) := pow_two q11EdgeS002G018082P08LogY
  have hBridge10 : (q11EdgeS002G018082P08LogY ^ 2) = N3.frac (32778515810889586089) (819933782814567781801) := hBridge9.trans hBridge8
  have hInt11 : (551234437479656276469275453929663751755081051157232348369065401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (819933782814567781801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (451975737540354931815616259927820860601996314932816888523103484136628265780066567201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35218256758571453956595826358929438095908190004347964822969 : Int) * (32778515810889586089 : Int) * (451975737540354931815616259927820860601996314932816888523103484136628265780066567201 : Int) = (1154402185992803427822218745038474978225506051428710307340050016661864570078241 : Int) * 551234437479656276469275453929663751755081051157232348369065401 * 819933782814567781801 := rfl
  have hBridge15 : (q11EdgeS002G018082P08LogP3 * (q11EdgeS002G018082P08LogY ^ 2)) = N3.frac (1154402185992803427822218745038474978225506051428710307340050016661864570078241) (451975737540354931815616259927820860601996314932816888523103484136628265780066567201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (451975737540354931815616259927820860601996314932816888523103484136628265780066567201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (451975737540354931815616259927820860601996314932816888523103484136628265780066567201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1154402185992803427822218745038474978225506051428710307340050016661864570078241 : Int) * 451975737540354931815616259927820860601996314932816888523103484136628265780066567201 = (1154402185992803427822218745038474978225506051428710307340050016661864570078241 : Int) * 451975737540354931815616259927820860601996314932816888523103484136628265780066567201 := rfl
  have hBridge19 : (q11EdgeS002G018082P08LogP3 * (q11EdgeS002G018082P08LogY ^ 2)) = q11EdgeS002G018082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P08LogY ^ 2) 3 q11EdgeS002G018082P08LogP3 q11EdgeS002G018082P08LogP4 q11EdgeS002G018082P08LogP3_exact hBridge19
theorem q11EdgeS002G018082P08LogP5_exact : (q11EdgeS002G018082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G018082P08LogP5 := by
  have hBridge1 : q11EdgeS002G018082P08LogP5 = N3.frac (37839590305690607830863179587024172492755420962410641985392087781962314321775088493833778835189449) (370590176221867470822048247194590343633122518041190599087421499350297718702699038728659382749039271309001) := rfl
  have hBridge2 : q11EdgeS002G018082P08LogP4 = N3.frac (1154402185992803427822218745038474978225506051428710307340050016661864570078241) (451975737540354931815616259927820860601996314932816888523103484136628265780066567201) := rfl
  have hBridge3 : q11EdgeS002G018082P08LogY = N3.frac (-5725252467) (28634485901) := rfl
  have hInt4 : (28634485901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28634485901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (819933782814567781801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-5725252467 : Int) * (-5725252467 : Int) * (819933782814567781801 : Int) = (32778515810889586089 : Int) * 28634485901 * 28634485901 := rfl
  have hBridge8 : (q11EdgeS002G018082P08LogY * q11EdgeS002G018082P08LogY) = N3.frac (32778515810889586089) (819933782814567781801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P08LogY ^ 2) = (q11EdgeS002G018082P08LogY * q11EdgeS002G018082P08LogY) := pow_two q11EdgeS002G018082P08LogY
  have hBridge10 : (q11EdgeS002G018082P08LogY ^ 2) = N3.frac (32778515810889586089) (819933782814567781801) := hBridge9.trans hBridge8
  have hInt11 : (451975737540354931815616259927820860601996314932816888523103484136628265780066567201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (819933782814567781801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (370590176221867470822048247194590343633122518041190599087421499350297718702699038728659382749039271309001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1154402185992803427822218745038474978225506051428710307340050016661864570078241 : Int) * (32778515810889586089 : Int) * (370590176221867470822048247194590343633122518041190599087421499350297718702699038728659382749039271309001 : Int) = (37839590305690607830863179587024172492755420962410641985392087781962314321775088493833778835189449 : Int) * 451975737540354931815616259927820860601996314932816888523103484136628265780066567201 * 819933782814567781801 := rfl
  have hBridge15 : (q11EdgeS002G018082P08LogP4 * (q11EdgeS002G018082P08LogY ^ 2)) = N3.frac (37839590305690607830863179587024172492755420962410641985392087781962314321775088493833778835189449) (370590176221867470822048247194590343633122518041190599087421499350297718702699038728659382749039271309001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (370590176221867470822048247194590343633122518041190599087421499350297718702699038728659382749039271309001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (370590176221867470822048247194590343633122518041190599087421499350297718702699038728659382749039271309001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37839590305690607830863179587024172492755420962410641985392087781962314321775088493833778835189449 : Int) * 370590176221867470822048247194590343633122518041190599087421499350297718702699038728659382749039271309001 = (37839590305690607830863179587024172492755420962410641985392087781962314321775088493833778835189449 : Int) * 370590176221867470822048247194590343633122518041190599087421499350297718702699038728659382749039271309001 := rfl
  have hBridge19 : (q11EdgeS002G018082P08LogP4 * (q11EdgeS002G018082P08LogY ^ 2)) = q11EdgeS002G018082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P08LogY ^ 2) 4 q11EdgeS002G018082P08LogP4 q11EdgeS002G018082P08LogP5 q11EdgeS002G018082P08LogP4_exact hBridge19
theorem q11EdgeS002G018082P08LogP6_exact : (q11EdgeS002G018082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G018082P08LogP6 := by
  have hBridge1 : q11EdgeS002G018082P08LogP6 = N3.frac (1240325609112663894901860160304431458328876145235874319797923837425723695321994705402176195572159230321775847509974961) (303859405063513084256184948846045281116483344107003592564671488438095376928365731825162386856104391123284045265792366215290801) := rfl
  have hBridge2 : q11EdgeS002G018082P08LogP5 = N3.frac (37839590305690607830863179587024172492755420962410641985392087781962314321775088493833778835189449) (370590176221867470822048247194590343633122518041190599087421499350297718702699038728659382749039271309001) := rfl
  have hBridge3 : q11EdgeS002G018082P08LogY = N3.frac (-5725252467) (28634485901) := rfl
  have hInt4 : (28634485901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28634485901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (819933782814567781801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-5725252467 : Int) * (-5725252467 : Int) * (819933782814567781801 : Int) = (32778515810889586089 : Int) * 28634485901 * 28634485901 := rfl
  have hBridge8 : (q11EdgeS002G018082P08LogY * q11EdgeS002G018082P08LogY) = N3.frac (32778515810889586089) (819933782814567781801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P08LogY ^ 2) = (q11EdgeS002G018082P08LogY * q11EdgeS002G018082P08LogY) := pow_two q11EdgeS002G018082P08LogY
  have hBridge10 : (q11EdgeS002G018082P08LogY ^ 2) = N3.frac (32778515810889586089) (819933782814567781801) := hBridge9.trans hBridge8
  have hInt11 : (370590176221867470822048247194590343633122518041190599087421499350297718702699038728659382749039271309001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (819933782814567781801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (303859405063513084256184948846045281116483344107003592564671488438095376928365731825162386856104391123284045265792366215290801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37839590305690607830863179587024172492755420962410641985392087781962314321775088493833778835189449 : Int) * (32778515810889586089 : Int) * (303859405063513084256184948846045281116483344107003592564671488438095376928365731825162386856104391123284045265792366215290801 : Int) = (1240325609112663894901860160304431458328876145235874319797923837425723695321994705402176195572159230321775847509974961 : Int) * 370590176221867470822048247194590343633122518041190599087421499350297718702699038728659382749039271309001 * 819933782814567781801 := rfl
  have hBridge15 : (q11EdgeS002G018082P08LogP5 * (q11EdgeS002G018082P08LogY ^ 2)) = N3.frac (1240325609112663894901860160304431458328876145235874319797923837425723695321994705402176195572159230321775847509974961) (303859405063513084256184948846045281116483344107003592564671488438095376928365731825162386856104391123284045265792366215290801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (303859405063513084256184948846045281116483344107003592564671488438095376928365731825162386856104391123284045265792366215290801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (303859405063513084256184948846045281116483344107003592564671488438095376928365731825162386856104391123284045265792366215290801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1240325609112663894901860160304431458328876145235874319797923837425723695321994705402176195572159230321775847509974961 : Int) * 303859405063513084256184948846045281116483344107003592564671488438095376928365731825162386856104391123284045265792366215290801 = (1240325609112663894901860160304431458328876145235874319797923837425723695321994705402176195572159230321775847509974961 : Int) * 303859405063513084256184948846045281116483344107003592564671488438095376928365731825162386856104391123284045265792366215290801 := rfl
  have hBridge19 : (q11EdgeS002G018082P08LogP5 * (q11EdgeS002G018082P08LogY ^ 2)) = q11EdgeS002G018082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P08LogY ^ 2) 5 q11EdgeS002G018082P08LogP5 q11EdgeS002G018082P08LogP6 q11EdgeS002G018082P08LogP5_exact hBridge19
def q11EdgeS002G018082P08LogPositive : QI := ⟨((79110337805 : Rat) / 274877906944), ((158220677481 : Rat) / 549755813888)⟩
theorem q11EdgeS002G018082P08LogPositive_exact : logPos q11EdgeS002G018082P08LogArgument q11EdgeS002G018082P08LogK = q11EdgeS002G018082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G018082P08LogArgument q11EdgeS002G018082P08LogK q11EdgeS002G018082P08LogDown q11EdgeS002G018082P08LogUp q11EdgeS002G018082P08LogY q11EdgeS002G018082P08LogH0 q11EdgeS002G018082P08LogP6 q11EdgeS002G018082P08LogPositive
    q11EdgeS002G018082P08LogDown_exact q11EdgeS002G018082P08LogUp_exact q11EdgeS002G018082P08LogY_exact q11EdgeS002G018082P08LogH0_exact q11EdgeS002G018082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082P08LogDown = N3.frac (11454616717) (17179869184) := rfl
  have hBridge5 : q11EdgeS002G018082P08LogUp = N3.frac (733095469889) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G018082P08LogY = N3.frac (-5725252467) (28634485901) := rfl
  have hBridge7 : q11EdgeS002G018082P08LogH0 = N3.frac (1878252422775738501469814172891324598258030389925929531968522767242857190963508488291528048432829718399516) (1852950881109337354110241235972951718165612590205952995437107496751488593513495193643296913745196356545005) := rfl
  have hBridge8 : q11EdgeS002G018082P08LogP6 = N3.frac (1240325609112663894901860160304431458328876145235874319797923837425723695321994705402176195572159230321775847509974961) (303859405063513084256184948846045281116483344107003592564671488438095376928365731825162386856104391123284045265792366215290801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (17179869184 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17179869183 rfl
  have hInt11 : (0 : Int) * 17179869184 < (11454616717 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11454616716 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G018082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (28634485901 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28634485900 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-5725252467 : Int) * 1 < (0 : Int) * 28634485901 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5725252466 rfl
  have hBridge16 : q11EdgeS002G018082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G018082P08LogY) = N3.frac (5725252467) (28634485901) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-5725252467) (28634485901))
  have hInt18 : (28634485901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1852950881109337354110241235972951718165612590205952995437107496751488593513495193643296913745196356545005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (53058295880370847705722347071176299991166959297280451734112571947951903431724498175610250299793638177964514744474505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-5725252467 : Int) * (1878252422775738501469814172891324598258030389925929531968522767242857190963508488291528048432829718399516 : Int) * (53058295880370847705722347071176299991166959297280451734112571947951903431724498175610250299793638177964514744474505 : Int) = (-10753469317145523843286936719377620679074572392484400000170940339502834920692517079566511574489753829057744270605972 : Int) * 28634485901 * 1852950881109337354110241235972951718165612590205952995437107496751488593513495193643296913745196356545005 := rfl
  have hBridge22 : (q11EdgeS002G018082P08LogY * q11EdgeS002G018082P08LogH0) = N3.frac (-10753469317145523843286936719377620679074572392484400000170940339502834920692517079566511574489753829057744270605972) (53058295880370847705722347071176299991166959297280451734112571947951903431724498175610250299793638177964514744474505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (53058295880370847705722347071176299991166959297280451734112571947951903431724498175610250299793638177964514744474505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53058295880370847705722347071176299991166959297280451734112571947951903431724498175610250299793638177964514744474505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-10753469317145523843286936719377620679074572392484400000170940339502834920692517079566511574489753829057744270605972 : Int) * (53058295880370847705722347071176299991166959297280451734112571947951903431724498175610250299793638177964514744474505 : Int) = (-21506938634291047686573873438755241358149144784968800000341880679005669841385034159133023148979507658115488541211944 : Int) * 1 * 53058295880370847705722347071176299991166959297280451734112571947951903431724498175610250299793638177964514744474505 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G018082P08LogY * q11EdgeS002G018082P08LogH0)) = N3.frac (-21506938634291047686573873438755241358149144784968800000341880679005669841385034159133023148979507658115488541211944) (53058295880370847705722347071176299991166959297280451734112571947951903431724498175610250299793638177964514744474505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (28634485901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (303859405063513084256184948846045281116483344107003592564671488438095376928365731825162386856104391123284045265792366215290801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8700857850177413420662752989780489821737523855533325806649434166377326581948569234919159363466628903403866546981577307985173171849496701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5725252467 : Int) * (1240325609112663894901860160304431458328876145235874319797923837425723695321994705402176195572159230321775847509974961 : Int) * (8700857850177413420662752989780489821737523855533325806649434166377326581948569234919159363466628903403866546981577307985173171849496701 : Int) = (7101177253455556645228703605671961677829805847849139746325010391699731515902606546464747490868179109916568374777499952573478787 : Int) * 28634485901 * 303859405063513084256184948846045281116483344107003592564671488438095376928365731825162386856104391123284045265792366215290801 := rfl
  have hBridge32 : ((-q11EdgeS002G018082P08LogY) * q11EdgeS002G018082P08LogP6) = N3.frac (7101177253455556645228703605671961677829805847849139746325010391699731515902606546464747490868179109916568374777499952573478787) (8700857850177413420662752989780489821737523855533325806649434166377326581948569234919159363466628903403866546981577307985173171849496701) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (28634485901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (28634485901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (819933782814567781801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-5725252467 : Int) * (-5725252467 : Int) * (819933782814567781801 : Int) = (32778515810889586089 : Int) * 28634485901 * 28634485901 := rfl
  have hBridge37 : (q11EdgeS002G018082P08LogY * q11EdgeS002G018082P08LogY) = N3.frac (32778515810889586089) (819933782814567781801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G018082P08LogY ^ 2) = (q11EdgeS002G018082P08LogY * q11EdgeS002G018082P08LogY) := pow_two q11EdgeS002G018082P08LogY
  have hBridge39 : (q11EdgeS002G018082P08LogY ^ 2) = N3.frac (32778515810889586089) (819933782814567781801) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (819933782814567781801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (819933782814567781801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 819933782814567781801 - (32778515810889586089 : Int) * 1) * (819933782814567781801 : Int) = (787155267003678195712 : Int) * 1 * 819933782814567781801 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G018082P08LogY ^ 2)) = N3.frac (787155267003678195712) (819933782814567781801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8700857850177413420662752989780489821737523855533325806649434166377326581948569234919159363466628903403866546981577307985173171849496701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (819933782814567781801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8353023412094694696241483770735888279695780382530492461241866014115325295044312362049661319325154550102599758928666865797824379996864512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (787155267003678195712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (7101177253455556645228703605671961677829805847849139746325010391699731515902606546464747490868179109916568374777499952573478787 : Int) * 819933782814567781801 * (8353023412094694696241483770735888279695780382530492461241866014115325295044312362049661319325154550102599758928666865797824379996864512 : Int) = (7101177253455556645228703605671961677829805847849139746325010391699731515902606546464747490868179109916568374777499952573478787 : Int) * 8700857850177413420662752989780489821737523855533325806649434166377326581948569234919159363466628903403866546981577307985173171849496701 * (787155267003678195712 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G018082P08LogY) * q11EdgeS002G018082P08LogP6) / ((1 : Rat) - (q11EdgeS002G018082P08LogY ^ 2))) = N3.frac (7101177253455556645228703605671961677829805847849139746325010391699731515902606546464747490868179109916568374777499952573478787) (8353023412094694696241483770735888279695780382530492461241866014115325295044312362049661319325154550102599758928666865797824379996864512) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8353023412094694696241483770735888279695780382530492461241866014115325295044312362049661319325154550102599758928666865797824379996864512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4176511706047347348120741885367944139847890191265246230620933007057662647522156181024830659662577275051299879464333432898912189998432256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (7101177253455556645228703605671961677829805847849139746325010391699731515902606546464747490868179109916568374777499952573478787 : Int) * (4176511706047347348120741885367944139847890191265246230620933007057662647522156181024830659662577275051299879464333432898912189998432256 : Int) = (7101177253455556645228703605671961677829805847849139746325010391699731515902606546464747490868179109916568374777499952573478787 : Int) * 1 * 8353023412094694696241483770735888279695780382530492461241866014115325295044312362049661319325154550102599758928666865797824379996864512 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G018082P08LogY) * q11EdgeS002G018082P08LogP6) / ((1 : Rat) - (q11EdgeS002G018082P08LogY ^ 2)))) = N3.frac (7101177253455556645228703605671961677829805847849139746325010391699731515902606546464747490868179109916568374777499952573478787) (4176511706047347348120741885367944139847890191265246230620933007057662647522156181024830659662577275051299879464333432898912189998432256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G018082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G018082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G018082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G018082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((733095469889 : Int) * 17179869184 - (11454616717 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := rfl
  have hBridge71 : (q11EdgeS002G018082P08LogUp - q11EdgeS002G018082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (733095469888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11454616717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 17179869184 * (733095469888 : Int) = (1 : Int) * 1099511627776 * (11454616717 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G018082P08LogUp - q11EdgeS002G018082P08LogDown) / q11EdgeS002G018082P08LogDown) = N3.frac (1) (733095469888) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (53058295880370847705722347071176299991166959297280451734112571947951903431724498175610250299793638177964514744474505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4176511706047347348120741885367944139847890191265246230620933007057662647522156181024830659662577275051299879464333432898912189998432256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (20882558530236736740603709426839720699239450956326231153104665035288313237610780905124153298312886375256499397321667164494560949992161280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-21506938634291047686573873438755241358149144784968800000341880679005669841385034159133023148979507658115488541211944 : Int) * 4176511706047347348120741885367944139847890191265246230620933007057662647522156181024830659662577275051299879464333432898912189998432256 - (7101177253455556645228703605671961677829805847849139746325010391699731515902606546464747490868179109916568374777499952573478787 : Int) * 53058295880370847705722347071176299991166959297280451734112571947951903431724498175610250299793638177964514744474505) * (20882558530236736740603709426839720699239450956326231153104665035288313237610780905124153298312886375256499397321667164494560949992161280 : Int) = (-8464650047059432130726626290977684878448304845356450535017325021314998179777066837798405471392358324109203180451381791318559216719385999 : Int) * 53058295880370847705722347071176299991166959297280451734112571947951903431724498175610250299793638177964514744474505 * 4176511706047347348120741885367944139847890191265246230620933007057662647522156181024830659662577275051299879464333432898912189998432256 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G018082P08LogY * q11EdgeS002G018082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G018082P08LogY) * q11EdgeS002G018082P08LogP6) / ((1 : Rat) - (q11EdgeS002G018082P08LogY ^ 2))))) = N3.frac (-8464650047059432130726626290977684878448304845356450535017325021314998179777066837798405471392358324109203180451381791318559216719385999) (20882558530236736740603709426839720699239450956326231153104665035288313237610780905124153298312886375256499397321667164494560949992161280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G018082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (20882558530236736740603709426839720699239450956326231153104665035288313237610780905124153298312886375256499397321667164494560949992161280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1991515973113702463207598631557437963413186164505599131880251410988646816025808420669951753455437314534807147724310604524093718528000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-8464650047059432130726626290977684878448304845356450535017325021314998179777066837798405471392358324109203180451381791318559216719385999 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 20882558530236736740603709426839720699239450956326231153104665035288313237610780905124153298312886375256499397321667164494560949992161280) * (1991515973113702463207598631557437963413186164505599131880251410988646816025808420669951753455437314534807147724310604524093718528000000000000000000000 : Int) = (573161747079105126481747503304805753575027071110808726415501580177150057907120863325522870345655151747151510138053463403987576733302839459811841168801 : Int) * 20882558530236736740603709426839720699239450956326231153104665035288313237610780905124153298312886375256499397321667164494560949992161280 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G018082P08LogY * q11EdgeS002G018082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G018082P08LogY) * q11EdgeS002G018082P08LogP6) / ((1 : Rat) - (q11EdgeS002G018082P08LogY ^ 2))))) + ((q11EdgeS002G018082P08LogK : Rat) * L2.lo)) = N3.frac (573161747079105126481747503304805753575027071110808726415501580177150057907120863325522870345655151747151510138053463403987576733302839459811841168801) (1991515973113702463207598631557437963413186164505599131880251410988646816025808420669951753455437314534807147724310604524093718528000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (53058295880370847705722347071176299991166959297280451734112571947951903431724498175610250299793638177964514744474505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4176511706047347348120741885367944139847890191265246230620933007057662647522156181024830659662577275051299879464333432898912189998432256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (20882558530236736740603709426839720699239450956326231153104665035288313237610780905124153298312886375256499397321667164494560949992161280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-21506938634291047686573873438755241358149144784968800000341880679005669841385034159133023148979507658115488541211944 : Int) * 4176511706047347348120741885367944139847890191265246230620933007057662647522156181024830659662577275051299879464333432898912189998432256 + (7101177253455556645228703605671961677829805847849139746325010391699731515902606546464747490868179109916568374777499952573478787 : Int) * 53058295880370847705722347071176299991166959297280451734112571947951903431724498175610250299793638177964514744474505) * (20882558530236736740603709426839720699239450956326231153104665035288313237610780905124153298312886375256499397321667164494560949992161280 : Int) = (-8464649976047659596171059838690648821728688067058392056525927558064894262779751678772340006744883415427412081285698043543559690984598129 : Int) * 53058295880370847705722347071176299991166959297280451734112571947951903431724498175610250299793638177964514744474505 * 4176511706047347348120741885367944139847890191265246230620933007057662647522156181024830659662577275051299879464333432898912189998432256 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G018082P08LogY * q11EdgeS002G018082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G018082P08LogY) * q11EdgeS002G018082P08LogP6) / ((1 : Rat) - (q11EdgeS002G018082P08LogY ^ 2))))) = N3.frac (-8464649976047659596171059838690648821728688067058392056525927558064894262779751678772340006744883415427412081285698043543559690984598129) (20882558530236736740603709426839720699239450956326231153104665035288313237610780905124153298312886375256499397321667164494560949992161280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (20882558530236736740603709426839720699239450956326231153104665035288313237610780905124153298312886375256499397321667164494560949992161280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (733095469888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (20882558530236736740603709426839720699239450956326231153104665035288313237610780905124153298312886375256499397321667164494560949992161280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-8464649976047659596171059838690648821728688067058392056525927558064894262779751678772340006744883415427412081285698043543559690984598129 : Int) * 733095469888 + (1 : Int) * 20882558530236736740603709426839720699239450956326231153104665035288313237610780905124153298312886375256499397321667164494560949992161280) * (20882558530236736740603709426839720699239450956326231153104665035288313237610780905124153298312886375256499397321667164494560949992161280 : Int) = (-8464649976019174140472599298784664557637805117969348659143729722822629264767389123844814145676601204192413597345296216209056216524499569 : Int) * 20882558530236736740603709426839720699239450956326231153104665035288313237610780905124153298312886375256499397321667164494560949992161280 * 733095469888 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G018082P08LogY * q11EdgeS002G018082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G018082P08LogY) * q11EdgeS002G018082P08LogP6) / ((1 : Rat) - (q11EdgeS002G018082P08LogY ^ 2))))) + ((q11EdgeS002G018082P08LogUp - q11EdgeS002G018082P08LogDown) / q11EdgeS002G018082P08LogDown)) = N3.frac (-8464649976019174140472599298784664557637805117969348659143729722822629264767389123844814145676601204192413597345296216209056216524499569) (20882558530236736740603709426839720699239450956326231153104665035288313237610780905124153298312886375256499397321667164494560949992161280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G018082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (20882558530236736740603709426839720699239450956326231153104665035288313237610780905124153298312886375256499397321667164494560949992161280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1991515973113702463207598631557437963413186164505599131880251410988646816025808420669951753455437314534807147724310604524093718528000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-8464649976019174140472599298784664557637805117969348659143729722822629264767389123844814145676601204192413597345296216209056216524499569 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 20882558530236736740603709426839720699239450956326231153104665035288313237610780905124153298312886375256499397321667164494560949992161280) * (1991515973113702463207598631557437963413186164505599131880251410988646816025808420669951753455437314534807147724310604524093718528000000000000000000000 : Int) = (573161753854032074101653885934510902038381509588700800673622569924073041664405254632293160620596395950901523146590609160209300250931327730046384106079 : Int) * 20882558530236736740603709426839720699239450956326231153104665035288313237610780905124153298312886375256499397321667164494560949992161280 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G018082P08LogY * q11EdgeS002G018082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G018082P08LogY) * q11EdgeS002G018082P08LogP6) / ((1 : Rat) - (q11EdgeS002G018082P08LogY ^ 2))))) + ((q11EdgeS002G018082P08LogUp - q11EdgeS002G018082P08LogDown) / q11EdgeS002G018082P08LogDown)) + ((q11EdgeS002G018082P08LogK : Rat) * L2.hi)) = N3.frac (573161753854032074101653885934510902038381509588700800673622569924073041664405254632293160620596395950901523146590609160209300250931327730046384106079) (1991515973113702463207598631557437963413186164505599131880251410988646816025808420669951753455437314534807147724310604524093718528000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1991515973113702463207598631557437963413186164505599131880251410988646816025808420669951753455437314534807147724310604524093718528000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (316441351220 : Int) * 1991515973113702463207598631557437963413186164505599131880251410988646816025808420669951753455437314534807147724310604524093718528000000000000000000000 ≤ (573161747079105126481747503304805753575027071110808726415501580177150057907120863325522870345655151747151510138053463403987576733302839459811841168801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1569692900917714970232311412974793238750014701047856413519480067513553226962361224420207799268327735192734288853565046400840239060522018187957896216576 rfl
  have hInt115 : (573161747079105126481747503304805753575027071110808726415501580177150057907120863325522870345655151747151510138053463403987576733302839459811841168801 : Int) * 1099511627776 < ((316441351220 : Int)+1) * 1991515973113702463207598631557437963413186164505599131880251410988646816025808420669951753455437314534807147724310604524093718528000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 421823072195987492975287218582644724663171463457742718360771343475093589063447196249743954187109579342072858870745558123253479467477981812042103783423 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G018082P08LogY * q11EdgeS002G018082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G018082P08LogY) * q11EdgeS002G018082P08LogP6) / ((1 : Rat) - (q11EdgeS002G018082P08LogY ^ 2))))) + ((q11EdgeS002G018082P08LogK : Rat) * L2.lo))) = N3.frac (316441351220) 1099511627776 := root129_rdn_cert (316441351220 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1991515973113702463207598631557437963413186164505599131880251410988646816025808420669951753455437314534807147724310604524093718528000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((316441354962 : Int)-1) * 1991515973113702463207598631557437963413186164505599131880251410988646816025808420669951753455437314534807147724310604524093718528000000000000000000000 < (573161753854032074101653885934510902038381509588700800673622569924073041664405254632293160620596395950901523146590609160209300250931327730046384106079 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 419393723607155816524829994469955846082135642397181073290447717264384057477405127647368119701235866877046767191911226206158995048226892457855946850303 rfl
  have hInt119 : (573161753854032074101653885934510902038381509588700800673622569924073041664405254632293160620596395950901523146590609160209300250931327730046384106079 : Int) * 1099511627776 ≤ (316441354962 : Int) * 1991515973113702463207598631557437963413186164505599131880251410988646816025808420669951753455437314534807147724310604524093718528000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1572122249506546646682768637087482117331050522108418058589803693724262758548403293022583633754201447657760380532399378317934723479773107542144053149696 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G018082P08LogY * q11EdgeS002G018082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G018082P08LogY) * q11EdgeS002G018082P08LogP6) / ((1 : Rat) - (q11EdgeS002G018082P08LogY ^ 2))))) + ((q11EdgeS002G018082P08LogUp - q11EdgeS002G018082P08LogDown) / q11EdgeS002G018082P08LogDown)) + ((q11EdgeS002G018082P08LogK : Rat) * L2.hi))) = N3.frac (316441354962) 1099511627776 := root129_rup_cert (316441354962 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G018082P08LogPositive.lo = N3.frac (79110337805) (274877906944) := rfl
  have hBridge122 : q11EdgeS002G018082P08LogPositive.hi = N3.frac (158220677481) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (316441351220 : Int) * 274877906944 = (79110337805 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G018082P08LogY * q11EdgeS002G018082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G018082P08LogY) * q11EdgeS002G018082P08LogP6) / ((1 : Rat) - (q11EdgeS002G018082P08LogY ^ 2))))) + ((q11EdgeS002G018082P08LogK : Rat) * L2.lo))) = q11EdgeS002G018082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (316441354962 : Int) * 549755813888 = (158220677481 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G018082P08LogY * q11EdgeS002G018082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G018082P08LogY) * q11EdgeS002G018082P08LogP6) / ((1 : Rat) - (q11EdgeS002G018082P08LogY ^ 2))))) + ((q11EdgeS002G018082P08LogUp - q11EdgeS002G018082P08LogDown) / q11EdgeS002G018082P08LogDown)) + ((q11EdgeS002G018082P08LogK : Rat) * L2.hi))) = q11EdgeS002G018082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G018082P08LogValue : QI := ⟨((79110337805 : Rat) / 274877906944), ((158220677481 : Rat) / 549755813888)⟩
theorem q11EdgeS002G018082P08LogValue_exact : logI q11EdgeS002G018082P08LogArgument = q11EdgeS002G018082P08LogValue := by
  refine q11LogI082_exact q11EdgeS002G018082P08LogArgument q11EdgeS002G018082P08LogK q11EdgeS002G018082P08LogPositive q11EdgeS002G018082P08LogValue q11EdgeS002G018082P08LogK_exact q11EdgeS002G018082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082P08LogArgument = N3.frac (8232524526003326624193221073773548145041) (6173654601676642407004213614276025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6173654601676642407004213614276025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6173654601676642407004213614276024999999 rfl
  have hInt7 : (0 : Int) * 6173654601676642407004213614276025000000 < (8232524526003326624193221073773548145041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8232524526003326624193221073773548145040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G018082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G018082P08LogPositive.lo = N3.frac (79110337805) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G018082P08LogPositive.hi = N3.frac (158220677481) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G018082P08LogValue.lo = N3.frac (79110337805) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G018082P08LogValue.hi = N3.frac (158220677481) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (79110337805 : Int) * 274877906944 = (79110337805 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G018082P08LogPositive.lo = q11EdgeS002G018082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (158220677481 : Int) * 549755813888 = (158220677481 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G018082P08LogPositive.hi = q11EdgeS002G018082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G018082P08AtanMagnitude : Rat := ((89717010403272170071 : Rat) / 13541882081250000000)
def q11EdgeS002G018082P08AtanReduced : Rat := ((13541882081250000000 : Rat) / 89717010403272170071)
def q11EdgeS002G018082P08AtanRatio : Rat := ((-35549482078272170071 : Rat) / 372409923694338680284)
def q11EdgeS002G018082P08AtanDown : Rat := ((-104957108873 : Rat) / 1099511627776)
def q11EdgeS002G018082P08AtanUp : Rat := ((-13119638609 : Rat) / 137438953472)
def q11EdgeS002G018082P08AtanIndex : Nat := 1
theorem q11EdgeS002G018082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G018082P08AtanArgument = q11EdgeS002G018082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS002G018082P08AtanArgument = N3.frac (89717010403272170071) (13541882081250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13541882081250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13541882081249999999 rfl
  have hInt5 : (0 : Int) * 13541882081250000000 ≤ (89717010403272170071 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89717010403272170071 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G018082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G018082P08AtanMagnitude = N3.frac (89717010403272170071) (13541882081250000000) := rfl
  have hInt8 : (13541882081250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13541882081250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (89717010403272170071 : Int) * 13541882081250000000 = (89717010403272170071 : Int) * 13541882081250000000 := rfl
  have hBridge11 : q11EdgeS002G018082P08AtanArgument = q11EdgeS002G018082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G018082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS002G018082P08AtanMagnitude = q11EdgeS002G018082P08AtanReduced := by
  have hBridge1 : q11EdgeS002G018082P08AtanMagnitude = N3.frac (89717010403272170071) (13541882081250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13541882081250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13541882081249999999 rfl
  have hInt5 : (1 : Int) * 13541882081250000000 < (89717010403272170071 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76175128322022170070 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G018082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (13541882081250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (89717010403272170071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (89717010403272170071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 13541882081250000000 * (89717010403272170071 : Int) = (13541882081250000000 : Int) * 1 * (89717010403272170071 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G018082P08AtanMagnitude) = N3.frac (13541882081250000000) (89717010403272170071) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G018082P08AtanReduced = N3.frac (13541882081250000000) (89717010403272170071) := rfl
  have hInt14 : (89717010403272170071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (89717010403272170071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (13541882081250000000 : Int) * 89717010403272170071 = (13541882081250000000 : Int) * 89717010403272170071 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G018082P08AtanMagnitude) = q11EdgeS002G018082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G018082P08AtanIndex_exact : atIdx q11EdgeS002G018082P08AtanReduced = q11EdgeS002G018082P08AtanIndex := by
  have hBridge1 : q11EdgeS002G018082P08AtanReduced = N3.frac (13541882081250000000) (89717010403272170071) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (89717010403272170071 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89717010403272170070 rfl
  have hInt12 : (1 : Int) * 89717010403272170071 ≤ (13541882081250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18618046246727829929 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G018082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (89717010403272170071 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89717010403272170070 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (13541882081250000000 : Int) * 8 < (3 : Int) * 89717010403272170071 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160815974559816510212 rfl
  have hBridge25 : q11EdgeS002G018082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G018082P08AtanIndex]
theorem q11EdgeS002G018082P08AtanRatio_exact : (q11EdgeS002G018082P08AtanReduced - (q11EdgeS002G018082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS002G018082P08AtanReduced * ((q11EdgeS002G018082P08AtanIndex : Rat) / 4)) = q11EdgeS002G018082P08AtanRatio := by
  have hBridge1 : q11EdgeS002G018082P08AtanReduced = N3.frac (13541882081250000000) (89717010403272170071) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G018082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G018082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G018082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G018082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (89717010403272170071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (358868041613088680284 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((13541882081250000000 : Int) * 4 - (1 : Int) * 89717010403272170071) * (358868041613088680284 : Int) = (-35549482078272170071 : Int) * 89717010403272170071 * 4 := rfl
  have hBridge16 : (q11EdgeS002G018082P08AtanReduced - ((q11EdgeS002G018082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-35549482078272170071) (358868041613088680284) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (89717010403272170071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (89717010403272170071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13541882081250000000 : Int) * (1 : Int) * (89717010403272170071 : Int) = (3385470520312500000 : Int) * 89717010403272170071 * 4 := rfl
  have hBridge22 : (q11EdgeS002G018082P08AtanReduced * ((q11EdgeS002G018082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (3385470520312500000) (89717010403272170071) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (89717010403272170071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (89717010403272170071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 89717010403272170071 + (3385470520312500000 : Int) * 1) * (89717010403272170071 : Int) = (93102480923584670071 : Int) * 1 * 89717010403272170071 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G018082P08AtanReduced * ((q11EdgeS002G018082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (93102480923584670071) (89717010403272170071) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (358868041613088680284 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (89717010403272170071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (372409923694338680284 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (93102480923584670071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-35549482078272170071 : Int) * 89717010403272170071 * (372409923694338680284 : Int) = (-35549482078272170071 : Int) * 358868041613088680284 * (93102480923584670071 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G018082P08AtanReduced - ((q11EdgeS002G018082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G018082P08AtanReduced * ((q11EdgeS002G018082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-35549482078272170071) (372409923694338680284) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G018082P08AtanRatio = N3.frac (-35549482078272170071) (372409923694338680284) := rfl
  have hInt35 : (372409923694338680284 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (372409923694338680284 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-35549482078272170071 : Int) * 372409923694338680284 = (-35549482078272170071 : Int) * 372409923694338680284 := rfl
  have hBridge38 : ((q11EdgeS002G018082P08AtanReduced - ((q11EdgeS002G018082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G018082P08AtanReduced * ((q11EdgeS002G018082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G018082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G018082P08AtanDown_exact : rdn q11EdgeS002G018082P08AtanRatio = q11EdgeS002G018082P08AtanDown := by
  have hBridge1 : q11EdgeS002G018082P08AtanRatio = N3.frac (-35549482078272170071) (372409923694338680284) := rfl
  have hInt2 : 0 < (372409923694338680284 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-104957108873 : Int) * 372409923694338680284 ≤ (-35549482078272170071 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97554083977807067836 rfl
  have hInt4 : (-35549482078272170071 : Int) * 1099511627776 < ((-104957108873 : Int)+1) * 372409923694338680284 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274855839716531612447 rfl
  have hBridge5 : (rdn q11EdgeS002G018082P08AtanRatio) = N3.frac (-104957108873) 1099511627776 := root129_rdn_cert (-104957108873 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G018082P08AtanDown = N3.frac (-104957108873) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-104957108873 : Int) * 1099511627776 = (-104957108873 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G018082P08AtanRatio) = q11EdgeS002G018082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G018082P08AtanUp_exact : rup q11EdgeS002G018082P08AtanRatio = q11EdgeS002G018082P08AtanUp := by
  have hBridge1 : q11EdgeS002G018082P08AtanRatio = N3.frac (-35549482078272170071) (372409923694338680284) := rfl
  have hInt2 : 0 < (372409923694338680284 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-104957108872 : Int)-1) * 372409923694338680284 < (-35549482078272170071 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97554083977807067835 rfl
  have hInt4 : (-35549482078272170071 : Int) * 1099511627776 ≤ (-104957108872 : Int) * 372409923694338680284 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 274855839716531612448 rfl
  have hBridge5 : (rup q11EdgeS002G018082P08AtanRatio) = N3.frac (-104957108872) 1099511627776 := root129_rup_cert (-104957108872 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G018082P08AtanUp = N3.frac (-13119638609) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-104957108872 : Int) * 137438953472 = (-13119638609 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G018082P08AtanRatio) = q11EdgeS002G018082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G018082P08AtanH0 : Rat := ((8920466278596071712726451944244365474707631032079145616928028786548627578581286807996400248110323803389209929746805106178453 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G018082P08AtanH1 : Rat := ((2453663940829386638678966270687761900555666220764067898009052574907606393584866980609290576130251003 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G018082P08AtanH2 : Rat := ((1216511628826472806719892112001388669413512243358956618076034726051471319413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G018082P08AtanH3 : Rat := ((143670858207797025190903901732624609183527148016799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G018082P08AtanH4 : Rat := ((13199040063434111943796775 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G018082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G018082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G018082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G018082P08AtanP1 : Rat := ((11015994702978775330129 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G018082P08AtanP2 : Rat := ((121352139296056436507256731099985132935156641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G018082P08AtanP3 : Rat := ((1336814523680500194258297566661480391378996596591715874045101736689 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G018082P08AtanP4 : Rat := ((14726341711729484757396000279637373650014520836590210844955964181262087256641167206402881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G018082P08AtanP5 : Rat := ((162225302290667395315154583791439170257840610469645858750575177726546410768603110911320839953675330533351701649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G018082P08AtanP6 : Rat := ((1787073070723122614640707315122835948262781605247204293375667016420655588831980928626908315262281823752597324377733169024363888682721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G018082P08AtanH6_exact : hsum (-q11EdgeS002G018082P08AtanDown ^ 2) 6 0 = q11EdgeS002G018082P08AtanH6 := by
  have hBridge1 : q11EdgeS002G018082P08AtanDown = N3.frac (-104957108873) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-104957108873 : Int) * (-104957108873 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11015994702978775330129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G018082P08AtanDown * q11EdgeS002G018082P08AtanDown) = N3.frac (11015994702978775330129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P08AtanDown ^ 2) = (q11EdgeS002G018082P08AtanDown * q11EdgeS002G018082P08AtanDown) := pow_two q11EdgeS002G018082P08AtanDown
  have hBridge8 : (q11EdgeS002G018082P08AtanDown ^ 2) = N3.frac (11015994702978775330129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082P08AtanDown ^ 2)) = N3.frac (-11015994702978775330129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11015994702978775330129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G018082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G018082P08AtanH5_exact : hsum (-q11EdgeS002G018082P08AtanDown ^ 2) 5 1 = q11EdgeS002G018082P08AtanH5 := by
  have hBridge1 : q11EdgeS002G018082P08AtanDown = N3.frac (-104957108873) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-104957108873 : Int) * (-104957108873 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11015994702978775330129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G018082P08AtanDown * q11EdgeS002G018082P08AtanDown) = N3.frac (11015994702978775330129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P08AtanDown ^ 2) = (q11EdgeS002G018082P08AtanDown * q11EdgeS002G018082P08AtanDown) := pow_two q11EdgeS002G018082P08AtanDown
  have hBridge8 : (q11EdgeS002G018082P08AtanDown ^ 2) = N3.frac (11015994702978775330129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082P08AtanDown ^ 2)) = N3.frac (-11015994702978775330129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11015994702978775330129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-11015994702978775330129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G018082P08AtanDown ^ 2)) * q11EdgeS002G018082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G018082P08AtanDown ^ 2)) * q11EdgeS002G018082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G018082P08AtanDown ^ 2)) * q11EdgeS002G018082P08AtanH6)) = q11EdgeS002G018082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082P08AtanDown ^ 2) 5 0 q11EdgeS002G018082P08AtanH6 q11EdgeS002G018082P08AtanH5 q11EdgeS002G018082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e11eafe16157f26c : q11EdgeS002G018082P08AtanH4 = N3.frac (13199040063434111943796775) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G018082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P08AtanH4_exact : hsum (-q11EdgeS002G018082P08AtanDown ^ 2) 4 2 = q11EdgeS002G018082P08AtanH4 := by
  have hBridge1 : q11EdgeS002G018082P08AtanDown = N3.frac (-104957108873) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-104957108873 : Int) * (-104957108873 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11015994702978775330129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G018082P08AtanDown * q11EdgeS002G018082P08AtanDown) = N3.frac (11015994702978775330129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P08AtanDown ^ 2) = (q11EdgeS002G018082P08AtanDown * q11EdgeS002G018082P08AtanDown) := pow_two q11EdgeS002G018082P08AtanDown
  have hBridge8 : (q11EdgeS002G018082P08AtanDown ^ 2) = N3.frac (11015994702978775330129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082P08AtanDown ^ 2)) = N3.frac (-11015994702978775330129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11015994702978775330129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082P08AtanH4 = N3.frac (13199040063434111943796775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e11eafe16157f26c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11015994702978775330129 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-11015994702978775330129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G018082P08AtanDown ^ 2)) * q11EdgeS002G018082P08AtanH5) = N3.frac (-11015994702978775330129) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-11015994702978775330129 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13199040063434111943796775 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G018082P08AtanDown ^ 2)) * q11EdgeS002G018082P08AtanH5)) = N3.frac (13199040063434111943796775) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13199040063434111943796775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13199040063434111943796775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G018082P08AtanDown ^ 2)) * q11EdgeS002G018082P08AtanH5)) = q11EdgeS002G018082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082P08AtanDown ^ 2) 4 1 q11EdgeS002G018082P08AtanH5 q11EdgeS002G018082P08AtanH4 q11EdgeS002G018082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7305f73b16b8b93f : q11EdgeS002G018082P08AtanH3 = N3.frac (143670858207797025190903901732624609183527148016799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G018082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P08AtanH3_exact : hsum (-q11EdgeS002G018082P08AtanDown ^ 2) 3 3 = q11EdgeS002G018082P08AtanH3 := by
  have hBridge1 : q11EdgeS002G018082P08AtanDown = N3.frac (-104957108873) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-104957108873 : Int) * (-104957108873 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11015994702978775330129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G018082P08AtanDown * q11EdgeS002G018082P08AtanDown) = N3.frac (11015994702978775330129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P08AtanDown ^ 2) = (q11EdgeS002G018082P08AtanDown * q11EdgeS002G018082P08AtanDown) := pow_two q11EdgeS002G018082P08AtanDown
  have hBridge8 : (q11EdgeS002G018082P08AtanDown ^ 2) = N3.frac (11015994702978775330129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082P08AtanDown ^ 2)) = N3.frac (-11015994702978775330129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11015994702978775330129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082P08AtanH3 = N3.frac (143670858207797025190903901732624609183527148016799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7305f73b16b8b93f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082P08AtanH4 = N3.frac (13199040063434111943796775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e11eafe16157f26c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-11015994702978775330129 : Int) * (13199040063434111943796775 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-145400555423194815894413815183915680344310533975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082P08AtanDown ^ 2)) * q11EdgeS002G018082P08AtanH4) = N3.frac (-145400555423194815894413815183915680344310533975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-145400555423194815894413815183915680344310533975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143670858207797025190903901732624609183527148016799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G018082P08AtanDown ^ 2)) * q11EdgeS002G018082P08AtanH4)) = N3.frac (143670858207797025190903901732624609183527148016799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143670858207797025190903901732624609183527148016799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143670858207797025190903901732624609183527148016799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G018082P08AtanDown ^ 2)) * q11EdgeS002G018082P08AtanH4)) = q11EdgeS002G018082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082P08AtanDown ^ 2) 3 2 q11EdgeS002G018082P08AtanH4 q11EdgeS002G018082P08AtanH3 q11EdgeS002G018082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_da96cdfad8130ad6 : q11EdgeS002G018082P08AtanH2 = N3.frac (1216511628826472806719892112001388669413512243358956618076034726051471319413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G018082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P08AtanH2_exact : hsum (-q11EdgeS002G018082P08AtanDown ^ 2) 2 4 = q11EdgeS002G018082P08AtanH2 := by
  have hBridge1 : q11EdgeS002G018082P08AtanDown = N3.frac (-104957108873) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-104957108873 : Int) * (-104957108873 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11015994702978775330129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G018082P08AtanDown * q11EdgeS002G018082P08AtanDown) = N3.frac (11015994702978775330129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P08AtanDown ^ 2) = (q11EdgeS002G018082P08AtanDown * q11EdgeS002G018082P08AtanDown) := pow_two q11EdgeS002G018082P08AtanDown
  have hBridge8 : (q11EdgeS002G018082P08AtanDown ^ 2) = N3.frac (11015994702978775330129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082P08AtanDown ^ 2)) = N3.frac (-11015994702978775330129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11015994702978775330129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082P08AtanH2 = N3.frac (1216511628826472806719892112001388669413512243358956618076034726051471319413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_da96cdfad8130ad6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082P08AtanH3 = N3.frac (143670858207797025190903901732624609183527148016799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7305f73b16b8b93f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-11015994702978775330129 : Int) * (143670858207797025190903901732624609183527148016799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1582677412989506736266611202690772410986819435169463980447674288862837071 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082P08AtanDown ^ 2)) * q11EdgeS002G018082P08AtanH3) = N3.frac (-1582677412989506736266611202690772410986819435169463980447674288862837071) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1582677412989506736266611202690772410986819435169463980447674288862837071 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1216511628826472806719892112001388669413512243358956618076034726051471319413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G018082P08AtanDown ^ 2)) * q11EdgeS002G018082P08AtanH3)) = N3.frac (1216511628826472806719892112001388669413512243358956618076034726051471319413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1216511628826472806719892112001388669413512243358956618076034726051471319413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1216511628826472806719892112001388669413512243358956618076034726051471319413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G018082P08AtanDown ^ 2)) * q11EdgeS002G018082P08AtanH3)) = q11EdgeS002G018082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082P08AtanDown ^ 2) 2 3 q11EdgeS002G018082P08AtanH3 q11EdgeS002G018082P08AtanH2 q11EdgeS002G018082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a12c774cec456916 : q11EdgeS002G018082P08AtanH1 = N3.frac (2453663940829386638678966270687761900555666220764067898009052574907606393584866980609290576130251003) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G018082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P08AtanH1_exact : hsum (-q11EdgeS002G018082P08AtanDown ^ 2) 1 5 = q11EdgeS002G018082P08AtanH1 := by
  have hBridge1 : q11EdgeS002G018082P08AtanDown = N3.frac (-104957108873) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-104957108873 : Int) * (-104957108873 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11015994702978775330129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G018082P08AtanDown * q11EdgeS002G018082P08AtanDown) = N3.frac (11015994702978775330129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P08AtanDown ^ 2) = (q11EdgeS002G018082P08AtanDown * q11EdgeS002G018082P08AtanDown) := pow_two q11EdgeS002G018082P08AtanDown
  have hBridge8 : (q11EdgeS002G018082P08AtanDown ^ 2) = N3.frac (11015994702978775330129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082P08AtanDown ^ 2)) = N3.frac (-11015994702978775330129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11015994702978775330129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082P08AtanH1 = N3.frac (2453663940829386638678966270687761900555666220764067898009052574907606393584866980609290576130251003) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a12c774cec456916
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082P08AtanH2 = N3.frac (1216511628826472806719892112001388669413512243358956618076034726051471319413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_da96cdfad8130ad6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-11015994702978775330129 : Int) * (1216511628826472806719892112001388669413512243358956618076034726051471319413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-13401085659264506487283799938070791810457502557866051279780482127057389691772854667230634281494277 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082P08AtanDown ^ 2)) * q11EdgeS002G018082P08AtanH2) = N3.frac (-13401085659264506487283799938070791810457502557866051279780482127057389691772854667230634281494277) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-13401085659264506487283799938070791810457502557866051279780482127057389691772854667230634281494277 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2453663940829386638678966270687761900555666220764067898009052574907606393584866980609290576130251003 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G018082P08AtanDown ^ 2)) * q11EdgeS002G018082P08AtanH2)) = N3.frac (2453663940829386638678966270687761900555666220764067898009052574907606393584866980609290576130251003) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2453663940829386638678966270687761900555666220764067898009052574907606393584866980609290576130251003 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2453663940829386638678966270687761900555666220764067898009052574907606393584866980609290576130251003 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G018082P08AtanDown ^ 2)) * q11EdgeS002G018082P08AtanH2)) = q11EdgeS002G018082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082P08AtanDown ^ 2) 1 4 q11EdgeS002G018082P08AtanH2 q11EdgeS002G018082P08AtanH1 q11EdgeS002G018082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fb272de04ab8be70 : q11EdgeS002G018082P08AtanH0 = N3.frac (8920466278596071712726451944244365474707631032079145616928028786548627578581286807996400248110323803389209929746805106178453) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G018082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P08AtanH0_exact : hsum (-q11EdgeS002G018082P08AtanDown ^ 2) 0 6 = q11EdgeS002G018082P08AtanH0 := by
  have hBridge1 : q11EdgeS002G018082P08AtanDown = N3.frac (-104957108873) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-104957108873 : Int) * (-104957108873 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11015994702978775330129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G018082P08AtanDown * q11EdgeS002G018082P08AtanDown) = N3.frac (11015994702978775330129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P08AtanDown ^ 2) = (q11EdgeS002G018082P08AtanDown * q11EdgeS002G018082P08AtanDown) := pow_two q11EdgeS002G018082P08AtanDown
  have hBridge8 : (q11EdgeS002G018082P08AtanDown ^ 2) = N3.frac (11015994702978775330129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082P08AtanDown ^ 2)) = N3.frac (-11015994702978775330129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11015994702978775330129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082P08AtanH0 = N3.frac (8920466278596071712726451944244365474707631032079145616928028786548627578581286807996400248110323803389209929746805106178453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fb272de04ab8be70
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082P08AtanH1 = N3.frac (2453663940829386638678966270687761900555666220764067898009052574907606393584866980609290576130251003) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a12c774cec456916
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-11015994702978775330129 : Int) * (2453663940829386638678966270687761900555666220764067898009052574907606393584866980609290576130251003 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-27029548975066550431307986746070669844799540074113855030205883864716431707067931395320901005353782536194561138764958369387 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082P08AtanDown ^ 2)) * q11EdgeS002G018082P08AtanH1) = N3.frac (-27029548975066550431307986746070669844799540074113855030205883864716431707067931395320901005353782536194561138764958369387) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-27029548975066550431307986746070669844799540074113855030205883864716431707067931395320901005353782536194561138764958369387 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8920466278596071712726451944244365474707631032079145616928028786548627578581286807996400248110323803389209929746805106178453 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G018082P08AtanDown ^ 2)) * q11EdgeS002G018082P08AtanH1)) = N3.frac (8920466278596071712726451944244365474707631032079145616928028786548627578581286807996400248110323803389209929746805106178453) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8920466278596071712726451944244365474707631032079145616928028786548627578581286807996400248110323803389209929746805106178453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8920466278596071712726451944244365474707631032079145616928028786548627578581286807996400248110323803389209929746805106178453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G018082P08AtanDown ^ 2)) * q11EdgeS002G018082P08AtanH1)) = q11EdgeS002G018082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082P08AtanDown ^ 2) 0 5 q11EdgeS002G018082P08AtanH1 q11EdgeS002G018082P08AtanH0 q11EdgeS002G018082P08AtanH1_exact hBridge33
theorem q11EdgeS002G018082P08AtanP0_exact : (q11EdgeS002G018082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G018082P08AtanP0 := by
  have hBridge1 : q11EdgeS002G018082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G018082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c9536b00661bd943 : q11EdgeS002G018082P08AtanP1 = N3.frac (11015994702978775330129) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G018082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P08AtanP1_exact : (q11EdgeS002G018082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G018082P08AtanP1 := by
  have hBridge1 : q11EdgeS002G018082P08AtanP1 = N3.frac (11015994702978775330129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c9536b00661bd943
  have hBridge2 : q11EdgeS002G018082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G018082P08AtanDown = N3.frac (-104957108873) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-104957108873 : Int) * (-104957108873 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11015994702978775330129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G018082P08AtanDown * q11EdgeS002G018082P08AtanDown) = N3.frac (11015994702978775330129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P08AtanDown ^ 2) = (q11EdgeS002G018082P08AtanDown * q11EdgeS002G018082P08AtanDown) := pow_two q11EdgeS002G018082P08AtanDown
  have hBridge10 : (q11EdgeS002G018082P08AtanDown ^ 2) = N3.frac (11015994702978775330129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11015994702978775330129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11015994702978775330129 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P08AtanP0 * (q11EdgeS002G018082P08AtanDown ^ 2)) = N3.frac (11015994702978775330129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11015994702978775330129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (11015994702978775330129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082P08AtanP0 * (q11EdgeS002G018082P08AtanDown ^ 2)) = q11EdgeS002G018082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P08AtanDown ^ 2) 0 q11EdgeS002G018082P08AtanP0 q11EdgeS002G018082P08AtanP1 q11EdgeS002G018082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_dd0f2bfd02957161 : q11EdgeS002G018082P08AtanP2 = N3.frac (121352139296056436507256731099985132935156641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G018082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P08AtanP2_exact : (q11EdgeS002G018082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G018082P08AtanP2 := by
  have hBridge1 : q11EdgeS002G018082P08AtanP2 = N3.frac (121352139296056436507256731099985132935156641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dd0f2bfd02957161
  have hBridge2 : q11EdgeS002G018082P08AtanP1 = N3.frac (11015994702978775330129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c9536b00661bd943
  have hBridge3 : q11EdgeS002G018082P08AtanDown = N3.frac (-104957108873) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-104957108873 : Int) * (-104957108873 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11015994702978775330129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G018082P08AtanDown * q11EdgeS002G018082P08AtanDown) = N3.frac (11015994702978775330129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P08AtanDown ^ 2) = (q11EdgeS002G018082P08AtanDown * q11EdgeS002G018082P08AtanDown) := pow_two q11EdgeS002G018082P08AtanDown
  have hBridge10 : (q11EdgeS002G018082P08AtanDown ^ 2) = N3.frac (11015994702978775330129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11015994702978775330129 : Int) * (11015994702978775330129 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (121352139296056436507256731099985132935156641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P08AtanP1 * (q11EdgeS002G018082P08AtanDown ^ 2)) = N3.frac (121352139296056436507256731099985132935156641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (121352139296056436507256731099985132935156641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (121352139296056436507256731099985132935156641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082P08AtanP1 * (q11EdgeS002G018082P08AtanDown ^ 2)) = q11EdgeS002G018082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P08AtanDown ^ 2) 1 q11EdgeS002G018082P08AtanP1 q11EdgeS002G018082P08AtanP2 q11EdgeS002G018082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fe5f98d8c6324699 : q11EdgeS002G018082P08AtanP3 = N3.frac (1336814523680500194258297566661480391378996596591715874045101736689) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G018082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P08AtanP3_exact : (q11EdgeS002G018082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G018082P08AtanP3 := by
  have hBridge1 : q11EdgeS002G018082P08AtanP3 = N3.frac (1336814523680500194258297566661480391378996596591715874045101736689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fe5f98d8c6324699
  have hBridge2 : q11EdgeS002G018082P08AtanP2 = N3.frac (121352139296056436507256731099985132935156641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dd0f2bfd02957161
  have hBridge3 : q11EdgeS002G018082P08AtanDown = N3.frac (-104957108873) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-104957108873 : Int) * (-104957108873 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11015994702978775330129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G018082P08AtanDown * q11EdgeS002G018082P08AtanDown) = N3.frac (11015994702978775330129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P08AtanDown ^ 2) = (q11EdgeS002G018082P08AtanDown * q11EdgeS002G018082P08AtanDown) := pow_two q11EdgeS002G018082P08AtanDown
  have hBridge10 : (q11EdgeS002G018082P08AtanDown ^ 2) = N3.frac (11015994702978775330129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (121352139296056436507256731099985132935156641 : Int) * (11015994702978775330129 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1336814523680500194258297566661480391378996596591715874045101736689 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P08AtanP2 * (q11EdgeS002G018082P08AtanDown ^ 2)) = N3.frac (1336814523680500194258297566661480391378996596591715874045101736689) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1336814523680500194258297566661480391378996596591715874045101736689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1336814523680500194258297566661480391378996596591715874045101736689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082P08AtanP2 * (q11EdgeS002G018082P08AtanDown ^ 2)) = q11EdgeS002G018082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P08AtanDown ^ 2) 2 q11EdgeS002G018082P08AtanP2 q11EdgeS002G018082P08AtanP3 q11EdgeS002G018082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_35f5eaaa73c89d84 : q11EdgeS002G018082P08AtanP4 = N3.frac (14726341711729484757396000279637373650014520836590210844955964181262087256641167206402881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G018082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P08AtanP4_exact : (q11EdgeS002G018082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G018082P08AtanP4 := by
  have hBridge1 : q11EdgeS002G018082P08AtanP4 = N3.frac (14726341711729484757396000279637373650014520836590210844955964181262087256641167206402881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_35f5eaaa73c89d84
  have hBridge2 : q11EdgeS002G018082P08AtanP3 = N3.frac (1336814523680500194258297566661480391378996596591715874045101736689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fe5f98d8c6324699
  have hBridge3 : q11EdgeS002G018082P08AtanDown = N3.frac (-104957108873) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-104957108873 : Int) * (-104957108873 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11015994702978775330129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G018082P08AtanDown * q11EdgeS002G018082P08AtanDown) = N3.frac (11015994702978775330129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P08AtanDown ^ 2) = (q11EdgeS002G018082P08AtanDown * q11EdgeS002G018082P08AtanDown) := pow_two q11EdgeS002G018082P08AtanDown
  have hBridge10 : (q11EdgeS002G018082P08AtanDown ^ 2) = N3.frac (11015994702978775330129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1336814523680500194258297566661480391378996596591715874045101736689 : Int) * (11015994702978775330129 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (14726341711729484757396000279637373650014520836590210844955964181262087256641167206402881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P08AtanP3 * (q11EdgeS002G018082P08AtanDown ^ 2)) = N3.frac (14726341711729484757396000279637373650014520836590210844955964181262087256641167206402881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14726341711729484757396000279637373650014520836590210844955964181262087256641167206402881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (14726341711729484757396000279637373650014520836590210844955964181262087256641167206402881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082P08AtanP3 * (q11EdgeS002G018082P08AtanDown ^ 2)) = q11EdgeS002G018082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P08AtanDown ^ 2) 3 q11EdgeS002G018082P08AtanP3 q11EdgeS002G018082P08AtanP4 q11EdgeS002G018082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_57303566b21e5a38 : q11EdgeS002G018082P08AtanP5 = N3.frac (162225302290667395315154583791439170257840610469645858750575177726546410768603110911320839953675330533351701649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G018082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P08AtanP5_exact : (q11EdgeS002G018082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G018082P08AtanP5 := by
  have hBridge1 : q11EdgeS002G018082P08AtanP5 = N3.frac (162225302290667395315154583791439170257840610469645858750575177726546410768603110911320839953675330533351701649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_57303566b21e5a38
  have hBridge2 : q11EdgeS002G018082P08AtanP4 = N3.frac (14726341711729484757396000279637373650014520836590210844955964181262087256641167206402881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_35f5eaaa73c89d84
  have hBridge3 : q11EdgeS002G018082P08AtanDown = N3.frac (-104957108873) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-104957108873 : Int) * (-104957108873 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11015994702978775330129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G018082P08AtanDown * q11EdgeS002G018082P08AtanDown) = N3.frac (11015994702978775330129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P08AtanDown ^ 2) = (q11EdgeS002G018082P08AtanDown * q11EdgeS002G018082P08AtanDown) := pow_two q11EdgeS002G018082P08AtanDown
  have hBridge10 : (q11EdgeS002G018082P08AtanDown ^ 2) = N3.frac (11015994702978775330129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14726341711729484757396000279637373650014520836590210844955964181262087256641167206402881 : Int) * (11015994702978775330129 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (162225302290667395315154583791439170257840610469645858750575177726546410768603110911320839953675330533351701649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P08AtanP4 * (q11EdgeS002G018082P08AtanDown ^ 2)) = N3.frac (162225302290667395315154583791439170257840610469645858750575177726546410768603110911320839953675330533351701649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (162225302290667395315154583791439170257840610469645858750575177726546410768603110911320839953675330533351701649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (162225302290667395315154583791439170257840610469645858750575177726546410768603110911320839953675330533351701649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082P08AtanP4 * (q11EdgeS002G018082P08AtanDown ^ 2)) = q11EdgeS002G018082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P08AtanDown ^ 2) 4 q11EdgeS002G018082P08AtanP4 q11EdgeS002G018082P08AtanP5 q11EdgeS002G018082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d3be8c9aa70f7063 : q11EdgeS002G018082P08AtanP6 = N3.frac (1787073070723122614640707315122835948262781605247204293375667016420655588831980928626908315262281823752597324377733169024363888682721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G018082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P08AtanP6_exact : (q11EdgeS002G018082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G018082P08AtanP6 := by
  have hBridge1 : q11EdgeS002G018082P08AtanP6 = N3.frac (1787073070723122614640707315122835948262781605247204293375667016420655588831980928626908315262281823752597324377733169024363888682721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d3be8c9aa70f7063
  have hBridge2 : q11EdgeS002G018082P08AtanP5 = N3.frac (162225302290667395315154583791439170257840610469645858750575177726546410768603110911320839953675330533351701649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_57303566b21e5a38
  have hBridge3 : q11EdgeS002G018082P08AtanDown = N3.frac (-104957108873) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-104957108873 : Int) * (-104957108873 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11015994702978775330129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G018082P08AtanDown * q11EdgeS002G018082P08AtanDown) = N3.frac (11015994702978775330129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P08AtanDown ^ 2) = (q11EdgeS002G018082P08AtanDown * q11EdgeS002G018082P08AtanDown) := pow_two q11EdgeS002G018082P08AtanDown
  have hBridge10 : (q11EdgeS002G018082P08AtanDown ^ 2) = N3.frac (11015994702978775330129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (162225302290667395315154583791439170257840610469645858750575177726546410768603110911320839953675330533351701649 : Int) * (11015994702978775330129 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1787073070723122614640707315122835948262781605247204293375667016420655588831980928626908315262281823752597324377733169024363888682721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P08AtanP5 * (q11EdgeS002G018082P08AtanDown ^ 2)) = N3.frac (1787073070723122614640707315122835948262781605247204293375667016420655588831980928626908315262281823752597324377733169024363888682721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1787073070723122614640707315122835948262781605247204293375667016420655588831980928626908315262281823752597324377733169024363888682721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1787073070723122614640707315122835948262781605247204293375667016420655588831980928626908315262281823752597324377733169024363888682721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082P08AtanP5 * (q11EdgeS002G018082P08AtanDown ^ 2)) = q11EdgeS002G018082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P08AtanDown ^ 2) 5 q11EdgeS002G018082P08AtanP5 q11EdgeS002G018082P08AtanP6 q11EdgeS002G018082P08AtanP5_exact hBridge19
def q11EdgeS002G018082P08AtanSeries : QI := ⟨((-14714395345462956017099294457721888081862496168772462492387688861233673063825600621733445790245359042206445821153056131809913872279490848951161131945346795994417 : Rat) / (45045 * 2 ^ 520)), ((-14714395345321037021111974687720217658776207042696923867749745870716568327373256749014406144060594886168945185128144475938846802247381636926739080069907332825807 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G018082P08AtanShifted : QI := ⟨((2208933354170930835973767366711962015687521723124792724853096628324977253327010220221023157981352372691276774198076504242835002670578298891922966113104933878446840448774378399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2208933354184465286151584194543445259410213149170225767580552216056535092588877503015789816657586767995514267239926296370446104047945172373168408677581585965577138787127848033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G018082P08AtanPositive : QI := ⟨((20952439624276031643821384433321953197519219664761700790307230110616082061595824149592816131042300583491162558757926798039783111411786923033935363301033358177907780945018164127 : Rat) / (4295825958251953125 * 2 ^ 520)), ((20952439624289566094072926201119777296509283155753933434940485018829644827578828862225527963148059261457758502454186766546825058132416768214485901526064714030081671046003354721 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G018082P08AtanValue : QI := ⟨((1562391980765 : Rat) / 1099511627776), ((1562391980767 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_fb213c6731ed794b : q11EdgeS002G018082P08AtanSeries.lo = N3.frac (-14714395345462956017099294457721888081862496168772462492387688861233673063825600621733445790245359042206445821153056131809913872279490848951161131945346795994417) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G018082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_00876b5c046745b8 : q11EdgeS002G018082P08AtanSeries.hi = N3.frac (-14714395345321037021111974687720217658776207042696923867749745870716568327373256749014406144060594886168945185128144475938846802247381636926739080069907332825807) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G018082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P08AtanSeries_exact : atser q11EdgeS002G018082P08AtanRatio = q11EdgeS002G018082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G018082P08AtanRatio q11EdgeS002G018082P08AtanDown q11EdgeS002G018082P08AtanUp q11EdgeS002G018082P08AtanH0 q11EdgeS002G018082P08AtanP6 q11EdgeS002G018082P08AtanSeries
    q11EdgeS002G018082P08AtanDown_exact q11EdgeS002G018082P08AtanUp_exact q11EdgeS002G018082P08AtanH0_exact q11EdgeS002G018082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082P08AtanDown = N3.frac (-104957108873) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G018082P08AtanUp = N3.frac (-13119638609) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G018082P08AtanH0 = N3.frac (8920466278596071712726451944244365474707631032079145616928028786548627578581286807996400248110323803389209929746805106178453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fb272de04ab8be70
  have hBridge7 : q11EdgeS002G018082P08AtanP6 = N3.frac (1787073070723122614640707315122835948262781605247204293375667016420655588831980928626908315262281823752597324377733169024363888682721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d3be8c9aa70f7063
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-104957108873 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104957108872 rfl
  have hBridge11 : q11EdgeS002G018082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-104957108873 : Int) * (8920466278596071712726451944244365474707631032079145616928028786548627578581286807996400248110323803389209929746805106178453 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-936266350400533048342745796379058392845691158077844242068735869155062382673886482387316827832999467947604752989888104853084216487713469 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G018082P08AtanDown * q11EdgeS002G018082P08AtanH0) = N3.frac (-936266350400533048342745796379058392845691158077844242068735869155062382673886482387316827832999467947604752989888104853084216487713469) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G018082P08AtanDown) = N3.frac (104957108873) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-104957108873) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (104957108873 : Int) * (1787073070723122614640707315122835948262781605247204293375667016420655588831980928626908315262281823752597324377733169024363888682721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (187566022847893209103373141451075011990334964155752529098702915731457827403074145230154058442372320926010354791242237198233471854042000550883433 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G018082P08AtanDown) * q11EdgeS002G018082P08AtanP6) = N3.frac (187566022847893209103373141451075011990334964155752529098702915731457827403074145230154058442372320926010354791242237198233471854042000550883433) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (187566022847893209103373141451075011990334964155752529098702915731457827403074145230154058442372320926010354791242237198233471854042000550883433 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (187566022847893209103373141451075011990334964155752529098702915731457827403074145230154058442372320926010354791242237198233471854042000550883433 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G018082P08AtanDown) * q11EdgeS002G018082P08AtanP6) / (13 : Rat)) = N3.frac (187566022847893209103373141451075011990334964155752529098702915731457827403074145230154058442372320926010354791242237198233471854042000550883433) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-936266350400533048342745796379058392845691158077844242068735869155062382673886482387316827832999467947604752989888104853084216487713469 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (187566022847893209103373141451075011990334964155752529098702915731457827403074145230154058442372320926010354791242237198233471854042000550883433 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-14714395345462956017099294457721888081862496168772462492387688861233673063825600621733445790245359042206445821153056131809913872279490848951161131945346795994417 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G018082P08AtanDown * q11EdgeS002G018082P08AtanH0) - (((-q11EdgeS002G018082P08AtanDown) * q11EdgeS002G018082P08AtanP6) / (13 : Rat))) = N3.frac (-14714395345462956017099294457721888081862496168772462492387688861233673063825600621733445790245359042206445821153056131809913872279490848951161131945346795994417) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-936266350400533048342745796379058392845691158077844242068735869155062382673886482387316827832999467947604752989888104853084216487713469 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (187566022847893209103373141451075011990334964155752529098702915731457827403074145230154058442372320926010354791242237198233471854042000550883433 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-14714395345461656184560958557782801705992240218939369471086089496207019052619581618989542486418914074581440180969038880051210563575707090991212620881529173803727 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G018082P08AtanDown * q11EdgeS002G018082P08AtanH0) + (((-q11EdgeS002G018082P08AtanDown) * q11EdgeS002G018082P08AtanP6) / (13 : Rat))) = N3.frac (-14714395345461656184560958557782801705992240218939369471086089496207019052619581618989542486418914074581440180969038880051210563575707090991212620881529173803727) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-13119638609 : Int) * 1099511627776 - (-104957108873 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS002G018082P08AtanUp - q11EdgeS002G018082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-14714395345461656184560958557782801705992240218939369471086089496207019052619581618989542486418914074581440180969038880051210563575707090991212620881529173803727 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-14714395345321037021111974687720217658776207042696923867749745870716568327373256749014406144060594886168945185128144475938846802247381636926739080069907332825807 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G018082P08AtanDown * q11EdgeS002G018082P08AtanH0) + (((-q11EdgeS002G018082P08AtanDown) * q11EdgeS002G018082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G018082P08AtanUp - q11EdgeS002G018082P08AtanDown)) = N3.frac (-14714395345321037021111974687720217658776207042696923867749745870716568327373256749014406144060594886168945185128144475938846802247381636926739080069907332825807) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G018082P08AtanSeries.lo = N3.frac (-14714395345462956017099294457721888081862496168772462492387688861233673063825600621733445790245359042206445821153056131809913872279490848951161131945346795994417) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fb213c6731ed794b
  have hBridge53 : q11EdgeS002G018082P08AtanSeries.hi = N3.frac (-14714395345321037021111974687720217658776207042696923867749745870716568327373256749014406144060594886168945185128144475938846802247381636926739080069907332825807) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00876b5c046745b8
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-14714395345462956017099294457721888081862496168772462492387688861233673063825600621733445790245359042206445821153056131809913872279490848951161131945346795994417 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-14714395345462956017099294457721888081862496168772462492387688861233673063825600621733445790245359042206445821153056131809913872279490848951161131945346795994417 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G018082P08AtanDown * q11EdgeS002G018082P08AtanH0) - (((-q11EdgeS002G018082P08AtanDown) * q11EdgeS002G018082P08AtanP6) / (13 : Rat))) = q11EdgeS002G018082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-14714395345321037021111974687720217658776207042696923867749745870716568327373256749014406144060594886168945185128144475938846802247381636926739080069907332825807 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-14714395345321037021111974687720217658776207042696923867749745870716568327373256749014406144060594886168945185128144475938846802247381636926739080069907332825807 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G018082P08AtanDown * q11EdgeS002G018082P08AtanH0) + (((-q11EdgeS002G018082P08AtanDown) * q11EdgeS002G018082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G018082P08AtanUp - q11EdgeS002G018082P08AtanDown)) = q11EdgeS002G018082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_55ec04dcace5f385 : q11EdgeS002G018082P08AtanShifted.lo = N3.frac (2208933354170930835973767366711962015687521723124792724853096628324977253327010220221023157981352372691276774198076504242835002670578298891922966113104933878446840448774378399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G018082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ffe9541f29109fb1 : q11EdgeS002G018082P08AtanShifted.hi = N3.frac (2208933354184465286151584194543445259410213149170225767580552216056535092588877503015789816657586767995514267239926296370446104047945172373168408677581585965577138787127848033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G018082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P08AtanShifted_exact : atanS q11EdgeS002G018082P08AtanReduced = q11EdgeS002G018082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G018082P08AtanReduced q11EdgeS002G018082P08AtanRatio q11EdgeS002G018082P08AtanIndex q11EdgeS002G018082P08AtanSeries q11EdgeS002G018082P08AtanShifted
    q11EdgeS002G018082P08AtanIndex_exact q11EdgeS002G018082P08AtanRatio_exact q11EdgeS002G018082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G018082P08AtanSeries.lo = N3.frac (-14714395345462956017099294457721888081862496168772462492387688861233673063825600621733445790245359042206445821153056131809913872279490848951161131945346795994417) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fb213c6731ed794b
  have hBridge9 : q11EdgeS002G018082P08AtanSeries.hi = N3.frac (-14714395345321037021111974687720217658776207042696923867749745870716568327373256749014406144060594886168945185128144475938846802247381636926739080069907332825807) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00876b5c046745b8
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-14714395345462956017099294457721888081862496168772462492387688861233673063825600621733445790245359042206445821153056131809913872279490848951161131945346795994417 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2208933354170930835973767366711962015687521723124792724853096628324977253327010220221023157981352372691276774198076504242835002670578298891922966113104933878446840448774378399 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G018082P08AtanSeries.lo) = N3.frac (2208933354170930835973767366711962015687521723124792724853096628324977253327010220221023157981352372691276774198076504242835002670578298891922966113104933878446840448774378399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-14714395345321037021111974687720217658776207042696923867749745870716568327373256749014406144060594886168945185128144475938846802247381636926739080069907332825807 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2208933354184465286151584194543445259410213149170225767580552216056535092588877503015789816657586767995514267239926296370446104047945172373168408677581585965577138787127848033 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G018082P08AtanSeries.hi) = N3.frac (2208933354184465286151584194543445259410213149170225767580552216056535092588877503015789816657586767995514267239926296370446104047945172373168408677581585965577138787127848033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G018082P08AtanShifted.lo = N3.frac (2208933354170930835973767366711962015687521723124792724853096628324977253327010220221023157981352372691276774198076504242835002670578298891922966113104933878446840448774378399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_55ec04dcace5f385
  have hBridge21 : q11EdgeS002G018082P08AtanShifted.hi = N3.frac (2208933354184465286151584194543445259410213149170225767580552216056535092588877503015789816657586767995514267239926296370446104047945172373168408677581585965577138787127848033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ffe9541f29109fb1
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2208933354170930835973767366711962015687521723124792724853096628324977253327010220221023157981352372691276774198076504242835002670578298891922966113104933878446840448774378399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2208933354170930835973767366711962015687521723124792724853096628324977253327010220221023157981352372691276774198076504242835002670578298891922966113104933878446840448774378399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G018082P08AtanSeries.lo) = q11EdgeS002G018082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2208933354184465286151584194543445259410213149170225767580552216056535092588877503015789816657586767995514267239926296370446104047945172373168408677581585965577138787127848033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2208933354184465286151584194543445259410213149170225767580552216056535092588877503015789816657586767995514267239926296370446104047945172373168408677581585965577138787127848033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G018082P08AtanSeries.hi) = q11EdgeS002G018082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G018082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_bb5d724ac6b6101e : q11EdgeS002G018082P08AtanPositive.lo = N3.frac (20952439624276031643821384433321953197519219664761700790307230110616082061595824149592816131042300583491162558757926798039783111411786923033935363301033358177907780945018164127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G018082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2d8c1f3633ba0c98 : q11EdgeS002G018082P08AtanPositive.hi = N3.frac (20952439624289566094072926201119777296509283155753933434940485018829644827578828862225527963148059261457758502454186766546825058132416768214485901526064714030081671046003354721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G018082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P08AtanPositive_exact : atanP q11EdgeS002G018082P08AtanMagnitude = q11EdgeS002G018082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G018082P08AtanMagnitude q11EdgeS002G018082P08AtanReduced q11EdgeS002G018082P08AtanShifted q11EdgeS002G018082P08AtanPositive
    q11EdgeS002G018082P08AtanReduced_exact q11EdgeS002G018082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082P08AtanMagnitude = N3.frac (89717010403272170071) (13541882081250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13541882081250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13541882081249999999 rfl
  have hInt7 : (1 : Int) * 13541882081250000000 < (89717010403272170071 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76175128322022170070 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G018082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G018082P08AtanShifted.lo = N3.frac (2208933354170930835973767366711962015687521723124792724853096628324977253327010220221023157981352372691276774198076504242835002670578298891922966113104933878446840448774378399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_55ec04dcace5f385
  have hBridge24 : q11EdgeS002G018082P08AtanShifted.hi = N3.frac (2208933354184465286151584194543445259410213149170225767580552216056535092588877503015789816657586767995514267239926296370446104047945172373168408677581585965577138787127848033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ffe9541f29109fb1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2208933354184465286151584194543445259410213149170225767580552216056535092588877503015789816657586767995514267239926296370446104047945172373168408677581585965577138787127848033 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20952439624276031643821384433321953197519219664761700790307230110616082061595824149592816131042300583491162558757926798039783111411786923033935363301033358177907780945018164127 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G018082P08AtanShifted.hi) = N3.frac (20952439624276031643821384433321953197519219664761700790307230110616082061595824149592816131042300583491162558757926798039783111411786923033935363301033358177907780945018164127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2208933354170930835973767366711962015687521723124792724853096628324977253327010220221023157981352372691276774198076504242835002670578298891922966113104933878446840448774378399 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20952439624289566094072926201119777296509283155753933434940485018829644827578828862225527963148059261457758502454186766546825058132416768214485901526064714030081671046003354721 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G018082P08AtanShifted.lo) = N3.frac (20952439624289566094072926201119777296509283155753933434940485018829644827578828862225527963148059261457758502454186766546825058132416768214485901526064714030081671046003354721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G018082P08AtanPositive.lo = N3.frac (20952439624276031643821384433321953197519219664761700790307230110616082061595824149592816131042300583491162558757926798039783111411786923033935363301033358177907780945018164127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bb5d724ac6b6101e
  have hBridge46 : q11EdgeS002G018082P08AtanPositive.hi = N3.frac (20952439624289566094072926201119777296509283155753933434940485018829644827578828862225527963148059261457758502454186766546825058132416768214485901526064714030081671046003354721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d8c1f3633ba0c98
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (20952439624276031643821384433321953197519219664761700790307230110616082061595824149592816131042300583491162558757926798039783111411786923033935363301033358177907780945018164127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20952439624276031643821384433321953197519219664761700790307230110616082061595824149592816131042300583491162558757926798039783111411786923033935363301033358177907780945018164127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G018082P08AtanShifted.hi) = q11EdgeS002G018082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (20952439624289566094072926201119777296509283155753933434940485018829644827578828862225527963148059261457758502454186766546825058132416768214485901526064714030081671046003354721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20952439624289566094072926201119777296509283155753933434940485018829644827578828862225527963148059261457758502454186766546825058132416768214485901526064714030081671046003354721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G018082P08AtanShifted.lo) = q11EdgeS002G018082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G018082P08AtanValue_exact : atanI q11EdgeS002G018082P08AtanArgument = q11EdgeS002G018082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G018082P08AtanArgument q11EdgeS002G018082P08AtanMagnitude q11EdgeS002G018082P08AtanPositive q11EdgeS002G018082P08AtanValue
    q11EdgeS002G018082P08AtanMagnitude_exact q11EdgeS002G018082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082P08AtanArgument = N3.frac (89717010403272170071) (13541882081250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13541882081250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13541882081249999999 rfl
  have hInt7 : (0 : Int) * 13541882081250000000 ≤ (89717010403272170071 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89717010403272170071 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G018082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G018082P08AtanPositive.lo = N3.frac (20952439624276031643821384433321953197519219664761700790307230110616082061595824149592816131042300583491162558757926798039783111411786923033935363301033358177907780945018164127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bb5d724ac6b6101e
  have hBridge10 : q11EdgeS002G018082P08AtanPositive.hi = N3.frac (20952439624289566094072926201119777296509283155753933434940485018829644827578828862225527963148059261457758502454186766546825058132416768214485901526064714030081671046003354721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d8c1f3633ba0c98
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1562391980765 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (20952439624276031643821384433321953197519219664761700790307230110616082061595824149592816131042300583491162558757926798039783111411786923033935363301033358177907780945018164127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7701140173010605587997221456991404953304263427651062407614431343640082821454706962105246819847806050751198144288258203993862357060599672646676370033558748872957197164899991552 rfl
  have hInt13 : (20952439624276031643821384433321953197519219664761700790307230110616082061595824149592816131042300583491162558757926798039783111411786923033935363301033358177907780945018164127 : Int) * 1099511627776 < ((1562391980765 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7043847820257565465477191532368515427855600668749922936613054623948951864450149570366443311034229225134970924364336135867156775050341080362041982492785443127042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS002G018082P08AtanPositive.lo) = N3.frac (1562391980765) 1099511627776 := root129_rdn_cert (1562391980765 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1562391980767 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (20952439624289566094072926201119777296509283155753933434940485018829644827578828862225527963148059261457758502454186766546825058132416768214485901526064714030081671046003354721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7837437606868416299561002419116751202603227804445531734422814442369520473821947373371498483455462582018673172079851221644429419383649819275093879171232090013317128443444330495 rfl
  have hInt17 : (20952439624289566094072926201119777296509283155753933434940485018829644827578828862225527963148059261457758502454186766546825058132416768214485901526064714030081671046003354721 : Int) * 1099511627776 ≤ (1562391980767 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6907550386399754753913410570243169178556636291955453609804671525219514212082909159100191647426572693867495896572743118216589712727290933733624473355112101986682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS002G018082P08AtanPositive.hi) = N3.frac (1562391980767) 1099511627776 := root129_rup_cert (1562391980767 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G018082P08AtanValue.lo = N3.frac (1562391980765) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G018082P08AtanValue.hi = N3.frac (1562391980767) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1562391980765 : Int) * 1099511627776 = (1562391980765 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G018082P08AtanPositive.lo) = q11EdgeS002G018082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1562391980767 : Int) * 1099511627776 = (1562391980767 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G018082P08AtanPositive.hi) = q11EdgeS002G018082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G018082P08 : EV := ⟨⟨((-805523507975 : Rat) / 1099511627776), ((-402761752919 : Rat) / 549755813888)⟩, ⟨((79110337805 : Rat) / 549755813888), ((158220677481 : Rat) / 1099511627776)⟩, ⟨((1562391980765 : Rat) / 1099511627776), ((1562391980767 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G018082P08AtU_exact : edge q11EdgeS002G018082P08U q11EdgeS002G018082Y = q11EdgeS002G018082P08 := by
  refine q11Edge082_exact q11EdgeS002G018082P08U q11EdgeS002G018082Y q11EdgeS002G018082P08LogArgument q11EdgeS002G018082P08AtanArgument q11EdgeS002G018082P08LogValue q11EdgeS002G018082P08AtanValue q11EdgeS002G018082P08
    q11EdgeS002G018082P08LogArgument_exact q11EdgeS002G018082P08AtanArgument_exact q11EdgeS002G018082P08LogValue_exact q11EdgeS002G018082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082P08U = N3.frac (89717010403272170071) (78572607196634645000) := rfl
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
  have hInt18 : (0 : Int) * 78572607196634645000 ≤ (89717010403272170071 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89717010403272170071 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G018082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15714521439326929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15714521439326928 rfl
  have hInt22 : (0 : Int) * 15714521439326929 ≤ (2708376416250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2708376416250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G018082P08LogValue.lo = N3.frac (79110337805) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G018082P08LogValue.hi = N3.frac (158220677481) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (79110337805 : Int) * (549755813888 : Int) = (79110337805 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P08LogValue.lo) = N3.frac (79110337805) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (158220677481 : Int) * (1099511627776 : Int) = (158220677481 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P08LogValue.hi) = N3.frac (158220677481) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G018082P08AtanValue.lo = N3.frac (1562391980765) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G018082P08AtanValue.hi = N3.frac (1562391980767) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((79110337805 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-470645476083 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P08LogValue.lo) - (1 : Rat)) = N3.frac (-470645476083) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (43195747618688005316552949760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (89717010403272170071 : Int) * (-470645476083 : Int) * (43195747618688005316552949760000 : Int) = (-42224905073991494304090338911893 : Int) * 78572607196634645000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G018082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P08LogValue.lo) - (1 : Rat))) = N3.frac (-42224905073991494304090338911893) (43195747618688005316552949760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1079893690467200132913823744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2708376416250000 : Int) * (1562391980765 : Int) * (1079893690467200132913823744 : Int) = (264471599602628102089453125 : Int) * 15714521439326929 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G018082Y * q11EdgeS002G018082P08AtanValue.lo) = N3.frac (264471599602628102089453125) (1079893690467200132913823744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (43195747618688005316552949760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1079893690467200132913823744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (43195747618688005316552949760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-42224905073991494304090338911893 : Int) * 1079893690467200132913823744 + (264471599602628102089453125 : Int) * 43195747618688005316552949760000) * (43195747618688005316552949760000 : Int) = (-31646041089886370220512213911893 : Int) * 43195747618688005316552949760000 * 1079893690467200132913823744 := rfl
  have hBridge57 : ((q11EdgeS002G018082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082P08AtanValue.lo)) = N3.frac (-31646041089886370220512213911893) (43195747618688005316552949760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((158220677481 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-941290950295 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P08LogValue.hi) - (1 : Rat)) = N3.frac (-941290950295) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (17278299047475202126621179904000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (89717010403272170071 : Int) * (-941290950295 : Int) * (17278299047475202126621179904000 : Int) = (-16889961996024492428731689524189 : Int) * 78572607196634645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G018082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P08LogValue.hi) - (1 : Rat))) = N3.frac (-16889961996024492428731689524189) (17278299047475202126621179904000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1079893690467200132913823744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2708376416250000 : Int) * (1562391980767 : Int) * (1079893690467200132913823744 : Int) = (264471599602966649141484375 : Int) * 15714521439326929 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G018082Y * q11EdgeS002G018082P08AtanValue.hi) = N3.frac (264471599602966649141484375) (1079893690467200132913823744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (17278299047475202126621179904000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1079893690467200132913823744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (17278299047475202126621179904000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-16889961996024492428731689524189 : Int) * 1079893690467200132913823744 + (264471599602966649141484375 : Int) * 17278299047475202126621179904000) * (17278299047475202126621179904000 : Int) = (-12658416402377026042467939524189 : Int) * 17278299047475202126621179904000 * 1079893690467200132913823744 := rfl
  have hBridge77 : ((q11EdgeS002G018082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082P08AtanValue.hi)) = N3.frac (-12658416402377026042467939524189) (17278299047475202126621179904000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (43195747618688005316552949760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-805523507975 : Int) * 43195747618688005316552949760000 ≤ (-31646041089886370220512213911893 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1170657613626042754149260460032 rfl
  have hInt80 : (-31646041089886370220512213911893 : Int) * 1099511627776 < ((-805523507975 : Int)+1) * 43195747618688005316552949760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42025090005061962562403689299967 rfl
  have hBridge81 : (rdn ((q11EdgeS002G018082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082P08AtanValue.lo))) = N3.frac (-805523507975) 1099511627776 := root129_rdn_cert (-805523507975 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (17278299047475202126621179904000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-805523505838 : Int)-1) * 17278299047475202126621179904000 < (-12658416402377026042467939524189 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12897418831173737207039143182335 rfl
  have hInt84 : (-12658416402377026042467939524189 : Int) * 1099511627776 ≤ (-805523505838 : Int) * 17278299047475202126621179904000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4380880216301464919582036721664 rfl
  have hBridge85 : (rup ((q11EdgeS002G018082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082P08AtanValue.hi))) = N3.frac (-805523505838) 1099511627776 := root129_rup_cert (-805523505838 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G018082P08.g.lo = N3.frac (-805523507975) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-805523507975 : Int) * 1099511627776 = (-805523507975 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G018082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082P08AtanValue.lo))) = q11EdgeS002G018082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G018082P08.g.hi = N3.frac (-402761752919) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-805523505838 : Int) * 549755813888 = (-402761752919 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G018082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082P08AtanValue.hi))) = q11EdgeS002G018082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G018082P08.l.lo = N3.frac (79110337805) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (79110337805 : Int) * 549755813888 = (79110337805 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P08LogValue.lo) = q11EdgeS002G018082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G018082P08.l.hi = N3.frac (158220677481) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (158220677481 : Int) * 1099511627776 = (158220677481 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P08LogValue.hi) = q11EdgeS002G018082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G018082P08.a.lo = N3.frac (1562391980765) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1562391980765 : Int) * 1099511627776 = (1562391980765 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G018082P08AtanValue.lo = q11EdgeS002G018082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G018082P08.a.hi = N3.frac (1562391980767) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1562391980767 : Int) * 1099511627776 = (1562391980767 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G018082P08AtanValue.hi = q11EdgeS002G018082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G018082P08_exact : edge (q11EdgeS002G018082X - pinnedEdge 8) q11EdgeS002G018082Y = q11EdgeS002G018082P08 := by
  rw [q11EdgeS002G018082P08U_exact]
  exact q11EdgeS002G018082P08AtU_exact

end Li2Lean.P0.Q11Data
end
