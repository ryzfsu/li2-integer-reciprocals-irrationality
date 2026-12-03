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
def q11EdgeS002G018082P00U : Rat := ((168289617599906815071 : Rat) / 78572607196634645000)
def q11EdgeS002G018082P00LogArgument : Rat := ((28504777962225345479466584882630992735041 : Rat) / 6173654601676642407004213614276025000000)
def q11EdgeS002G018082P00AtanArgument : Rat := ((56096539199968938357 : Rat) / 4513960693750000000)
theorem q11EdgeS002G018082P00U_exact : q11EdgeS002G018082X - pinnedEdge 0 = q11EdgeS002G018082P00U := by
  have hBridge1 : q11EdgeS002G018082X = N3.frac (187932769399065476321) (78572607196634645000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187932769399065476321 : Int) * 32 - (8 : Int) * 78572607196634645000) * (78572607196634645000 : Int) = (168289617599906815071 : Int) * 78572607196634645000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G018082X - pinnedEdge 0) = N3.frac (168289617599906815071) (78572607196634645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G018082P00U = N3.frac (168289617599906815071) (78572607196634645000) := rfl
  have hInt9 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (168289617599906815071 : Int) * 78572607196634645000 = (168289617599906815071 : Int) * 78572607196634645000 := rfl
  have hBridge12 : (q11EdgeS002G018082X - pinnedEdge 0) = q11EdgeS002G018082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G018082P00LogArgument_exact : q11EdgeS002G018082P00U ^ 2 + q11EdgeS002G018082Y ^ 2 = q11EdgeS002G018082P00LogArgument := by
  have hBridge1 : q11EdgeS002G018082P00U = N3.frac (168289617599906815071) (78572607196634645000) := rfl
  have hInt2 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (168289617599906815071 : Int) * (168289617599906815071 : Int) * (6173654601676642407004213614276025000000 : Int) = (28321395391922865647865022382630992735041 : Int) * 78572607196634645000 * 78572607196634645000 := rfl
  have hBridge6 : (q11EdgeS002G018082P00U * q11EdgeS002G018082P00U) = N3.frac (28321395391922865647865022382630992735041) (6173654601676642407004213614276025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P00U ^ 2) = (q11EdgeS002G018082P00U * q11EdgeS002G018082P00U) := pow_two q11EdgeS002G018082P00U
  have hBridge8 : (q11EdgeS002G018082P00U ^ 2) = N3.frac (28321395391922865647865022382630992735041) (6173654601676642407004213614276025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((28321395391922865647865022382630992735041 : Int) * 246946184067065696280168544571041 + (7335302812099193264062500000000 : Int) * 6173654601676642407004213614276025000000) * (6173654601676642407004213614276025000000 : Int) = (28504777962225345479466584882630992735041 : Int) * 6173654601676642407004213614276025000000 * 246946184067065696280168544571041 := rfl
  have hBridge21 : ((q11EdgeS002G018082P00U ^ 2) + (q11EdgeS002G018082Y ^ 2)) = N3.frac (28504777962225345479466584882630992735041) (6173654601676642407004213614276025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G018082P00LogArgument = N3.frac (28504777962225345479466584882630992735041) (6173654601676642407004213614276025000000) := rfl
  have hInt23 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28504777962225345479466584882630992735041 : Int) * 6173654601676642407004213614276025000000 = (28504777962225345479466584882630992735041 : Int) * 6173654601676642407004213614276025000000 := rfl
  have hBridge26 : ((q11EdgeS002G018082P00U ^ 2) + (q11EdgeS002G018082Y ^ 2)) = q11EdgeS002G018082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G018082P00AtanArgument_exact : q11EdgeS002G018082P00U / q11EdgeS002G018082Y = q11EdgeS002G018082P00AtanArgument := by
  have hBridge1 : q11EdgeS002G018082P00U = N3.frac (168289617599906815071) (78572607196634645000) := rfl
  have hBridge2 : q11EdgeS002G018082Y = N3.frac (2708376416250000) (15714521439326929) := rfl
  have hInt3 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4513960693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2708376416250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (168289617599906815071 : Int) * 15714521439326929 * (4513960693750000000 : Int) = (56096539199968938357 : Int) * 78572607196634645000 * (2708376416250000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G018082P00U / q11EdgeS002G018082Y) = N3.frac (56096539199968938357) (4513960693750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G018082P00AtanArgument = N3.frac (56096539199968938357) (4513960693750000000) := rfl
  have hInt10 : (4513960693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4513960693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (56096539199968938357 : Int) * 4513960693750000000 = (56096539199968938357 : Int) * 4513960693750000000 := rfl
  have hBridge13 : (q11EdgeS002G018082P00U / q11EdgeS002G018082Y) = q11EdgeS002G018082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G018082P00LogK : Int := 2
def q11EdgeS002G018082P00LogDown : Rat := ((317289118427 : Rat) / 274877906944)
def q11EdgeS002G018082P00LogUp : Rat := ((1269156473709 : Rat) / 1099511627776)
def q11EdgeS002G018082P00LogY : Rat := ((42411211483 : Rat) / 592167025371)
theorem q11EdgeS002G018082P00LogK_exact : logRed q11EdgeS002G018082P00LogArgument = q11EdgeS002G018082P00LogK := by
  have hBridge1 : q11EdgeS002G018082P00LogArgument = N3.frac (28504777962225345479466584882630992735041) (6173654601676642407004213614276025000000) := rfl
  have hInt2 : (6173654601676642407004213614276025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2134027203178896994898750580446135837439 : Int) * 28504777962225345479466584882630992735041 + (9853154333487169235005646435647653006943 : Int) * 6173654601676642407004213614276025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G018082P00LogArgument.num = (28504777962225345479466584882630992735041 : Int) ∧ q11EdgeS002G018082P00LogArgument.den = (6173654601676642407004213614276025000000 : Nat) := N3.canonical hInt2 (-2134027203178896994898750580446135837439) (9853154333487169235005646435647653006943) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 28504777962225345479466584882630992735041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (28504777962225345479466584882630992735041 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 28504777962225345479466584882630992735041 = 134 := N3.log2 hInt5 hInt6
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
  have hInt21 : (28504777962225345479466584882630992735041 : Int) * 1 * (24694618406706569628016854457104100000000 : Int) = (28504777962225345479466584882630992735041 : Int) * 6173654601676642407004213614276025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G018082P00LogArgument / pow2z (2 : Int)) = N3.frac (28504777962225345479466584882630992735041) (24694618406706569628016854457104100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (28504777962225345479466584882630992735041 : Int) * 3 ≤ (4 : Int) * 24694618406706569628016854457104100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13264139740150242073667663180523421794877 rfl
  have hBridge42 : (q11EdgeS002G018082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (24694618406706569628016854457104100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24694618406706569628016854457104099999999 rfl
  have hInt45 : (2 : Int) * 24694618406706569628016854457104100000000 ≤ (28504777962225345479466584882630992735041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36125097073262897182366045733684778205123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G018082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G018082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G018082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 28504777962225345479466584882630992735041 : Int) - (Nat.log2 6173654601676642407004213614276025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G018082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G018082P00LogDown_exact : rdn (q11EdgeS002G018082P00LogArgument / pow2z q11EdgeS002G018082P00LogK) = q11EdgeS002G018082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G018082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G018082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G018082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P00LogArgument = N3.frac (28504777962225345479466584882630992735041) (6173654601676642407004213614276025000000) := rfl
  have hInt10 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24694618406706569628016854457104100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28504777962225345479466584882630992735041 : Int) * 1 * (24694618406706569628016854457104100000000 : Int) = (28504777962225345479466584882630992735041 : Int) * 6173654601676642407004213614276025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P00LogArgument / pow2z q11EdgeS002G018082P00LogK) = N3.frac (28504777962225345479466584882630992735041) (24694618406706569628016854457104100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24694618406706569628016854457104100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1269156473708 : Int) * 24694618406706569628016854457104100000000 ≤ (28504777962225345479466584882630992735041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19462560481223644532774426182757384098816 rfl
  have hInt18 : (28504777962225345479466584882630992735041 : Int) * 1099511627776 < ((1269156473708 : Int)+1) * 24694618406706569628016854457104100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5232057925482925095242428274346715901183 rfl
  have hBridge19 : (rdn (q11EdgeS002G018082P00LogArgument / pow2z q11EdgeS002G018082P00LogK)) = N3.frac (1269156473708) 1099511627776 := root129_rdn_cert (1269156473708 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G018082P00LogDown = N3.frac (317289118427) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1269156473708 : Int) * 274877906944 = (317289118427 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G018082P00LogArgument / pow2z q11EdgeS002G018082P00LogK)) = q11EdgeS002G018082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G018082P00LogUp_exact : rup (q11EdgeS002G018082P00LogArgument / pow2z q11EdgeS002G018082P00LogK) = q11EdgeS002G018082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G018082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G018082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G018082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P00LogArgument = N3.frac (28504777962225345479466584882630992735041) (6173654601676642407004213614276025000000) := rfl
  have hInt10 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24694618406706569628016854457104100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28504777962225345479466584882630992735041 : Int) * 1 * (24694618406706569628016854457104100000000 : Int) = (28504777962225345479466584882630992735041 : Int) * 6173654601676642407004213614276025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P00LogArgument / pow2z q11EdgeS002G018082P00LogK) = N3.frac (28504777962225345479466584882630992735041) (24694618406706569628016854457104100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24694618406706569628016854457104100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1269156473709 : Int)-1) * 24694618406706569628016854457104100000000 < (28504777962225345479466584882630992735041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19462560481223644532774426182757384098815 rfl
  have hInt18 : (28504777962225345479466584882630992735041 : Int) * 1099511627776 ≤ (1269156473709 : Int) * 24694618406706569628016854457104100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5232057925482925095242428274346715901184 rfl
  have hBridge19 : (rup (q11EdgeS002G018082P00LogArgument / pow2z q11EdgeS002G018082P00LogK)) = N3.frac (1269156473709) 1099511627776 := root129_rup_cert (1269156473709 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G018082P00LogUp = N3.frac (1269156473709) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1269156473709 : Int) * 1099511627776 = (1269156473709 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G018082P00LogArgument / pow2z q11EdgeS002G018082P00LogK)) = q11EdgeS002G018082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G018082P00LogY_exact : logCoordinate q11EdgeS002G018082P00LogDown = q11EdgeS002G018082P00LogY := by
  have hBridge1 : q11EdgeS002G018082P00LogDown = N3.frac (317289118427) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((317289118427 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (42411211483 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G018082P00LogDown - (1 : Rat)) = N3.frac (42411211483) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((317289118427 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (592167025371 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G018082P00LogDown + (1 : Rat)) = N3.frac (592167025371) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (592167025371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (592167025371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42411211483 : Int) * 274877906944 * (592167025371 : Int) = (42411211483 : Int) * 274877906944 * (592167025371 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G018082P00LogDown - (1 : Rat)) / (q11EdgeS002G018082P00LogDown + (1 : Rat))) = N3.frac (42411211483) (592167025371) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G018082P00LogDown = ((q11EdgeS002G018082P00LogDown - (1 : Rat)) / (q11EdgeS002G018082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G018082P00LogDown = N3.frac (42411211483) (592167025371) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G018082P00LogY = N3.frac (42411211483) (592167025371) := rfl
  have hInt23 : (592167025371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (592167025371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42411211483 : Int) * 592167025371 = (42411211483 : Int) * 592167025371 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G018082P00LogDown = q11EdgeS002G018082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G018082P00LogH0 : Rat := ((681594221571459964953148420993091717078474568486941039048624702657825205929409829684254054734575782881229233460156465124 : Rat) / 680427216323913804132685321340500705156820686259897652446809390446575948666103947472423707762379378256707847284119355795)
def q11EdgeS002G018082P00LogH1 : Rat := ((648800912837803197567508923487245362588657225181600563330270276151708858611538712598950887954361 : Rat) / 1940408803047238411342180783482431016515273498829348741453206476774824586794869578429138408033995)
def q11EdgeS002G018082P00LogH2 : Rat := ((1110783580485120275058286752268561905277005739331920458777190936968856864 : Rat) / 5533562198298104650421380059454756490652788103286886016292046333813184195)
def q11EdgeS002G018082P00LogH3 : Rat := ((452673180249901806698068582339748779766449784045 : Rat) / 3156067994986138419665079049065359424270386385279)
def q11EdgeS002G018082P00LogH4 : Rat := ((143461779371823181262876 : Rat) / 1285759881768041378188017)
def q11EdgeS002G018082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G018082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G018082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G018082P00LogP1 : Rat := ((1798710859455751059289 : Rat) / 350661785936738557687641)
def q11EdgeS002G018082P00LogP2 : Rat := ((3235360755924046639895463266545045593185521 : Rat) / 122963688116343055311626456457091925620924144881)
def q11EdgeS002G018082P00LogP3 : Rat := ((5819478525937550362096876440529983433066185708601641555647354569 : Rat) / 43118666480244971301984779684063037589502244960677033893184776627115721)
def q11EdgeS002G018082P00LogP4 : Rat := ((10467559220973418494868660502949985869155935661957917337310540655794128455952324041441 : Rat) / 15120068595173286322146863247915046881937196094774146037297712806037594182817165546201078504161)
def q11EdgeS002G018082P00LogP5 : Rat := ((18828112442761069600200670530188437151895306208724458145904087578957457348385823218933502366987117283995449 : Rat) / 5302030257069458214020924581874031468754446905921280408676436808674617781813796993291613307239319830571749459356774201)
def q11EdgeS002G018082P00LogP6 : Rat := ((33866330313848284022536493511953340542454585193518491404581879034276131262275814958342901152701166436434368548478097528005175761 : Rat) / 1859219399034601262134966165405583896357677272936155312783600409220095833125786818311890032137439021863583613945449594302191968201119525349841)
theorem q11EdgeS002G018082P00LogH6_exact : hsum (q11EdgeS002G018082P00LogY ^ 2) 6 0 = q11EdgeS002G018082P00LogH6 := by
  have hBridge1 : q11EdgeS002G018082P00LogY = N3.frac (42411211483) (592167025371) := rfl
  have hInt2 : (592167025371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (592167025371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (350661785936738557687641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42411211483 : Int) * (42411211483 : Int) * (350661785936738557687641 : Int) = (1798710859455751059289 : Int) * 592167025371 * 592167025371 := rfl
  have hBridge6 : (q11EdgeS002G018082P00LogY * q11EdgeS002G018082P00LogY) = N3.frac (1798710859455751059289) (350661785936738557687641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P00LogY ^ 2) = (q11EdgeS002G018082P00LogY * q11EdgeS002G018082P00LogY) := pow_two q11EdgeS002G018082P00LogY
  have hBridge8 : (q11EdgeS002G018082P00LogY ^ 2) = N3.frac (1798710859455751059289) (350661785936738557687641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G018082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G018082P00LogH5_exact : hsum (q11EdgeS002G018082P00LogY ^ 2) 5 1 = q11EdgeS002G018082P00LogH5 := by
  have hBridge1 : q11EdgeS002G018082P00LogY = N3.frac (42411211483) (592167025371) := rfl
  have hInt2 : (592167025371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (592167025371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (350661785936738557687641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42411211483 : Int) * (42411211483 : Int) * (350661785936738557687641 : Int) = (1798710859455751059289 : Int) * 592167025371 * 592167025371 := rfl
  have hBridge6 : (q11EdgeS002G018082P00LogY * q11EdgeS002G018082P00LogY) = N3.frac (1798710859455751059289) (350661785936738557687641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P00LogY ^ 2) = (q11EdgeS002G018082P00LogY * q11EdgeS002G018082P00LogY) := pow_two q11EdgeS002G018082P00LogY
  have hBridge8 : (q11EdgeS002G018082P00LogY ^ 2) = N3.frac (1798710859455751059289) (350661785936738557687641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (350661785936738557687641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1798710859455751059289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 350661785936738557687641 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G018082P00LogY ^ 2) * q11EdgeS002G018082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G018082P00LogY ^ 2) * q11EdgeS002G018082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G018082P00LogY ^ 2) * q11EdgeS002G018082P00LogH6)) = q11EdgeS002G018082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082P00LogY ^ 2) 5 0 q11EdgeS002G018082P00LogH6 q11EdgeS002G018082P00LogH5 q11EdgeS002G018082P00LogH6_exact hBridge32
theorem q11EdgeS002G018082P00LogH4_exact : hsum (q11EdgeS002G018082P00LogY ^ 2) 4 2 = q11EdgeS002G018082P00LogH4 := by
  have hBridge1 : q11EdgeS002G018082P00LogY = N3.frac (42411211483) (592167025371) := rfl
  have hInt2 : (592167025371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (592167025371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (350661785936738557687641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42411211483 : Int) * (42411211483 : Int) * (350661785936738557687641 : Int) = (1798710859455751059289 : Int) * 592167025371 * 592167025371 := rfl
  have hBridge6 : (q11EdgeS002G018082P00LogY * q11EdgeS002G018082P00LogY) = N3.frac (1798710859455751059289) (350661785936738557687641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P00LogY ^ 2) = (q11EdgeS002G018082P00LogY * q11EdgeS002G018082P00LogY) := pow_two q11EdgeS002G018082P00LogY
  have hBridge8 : (q11EdgeS002G018082P00LogY ^ 2) = N3.frac (1798710859455751059289) (350661785936738557687641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P00LogH4 = N3.frac (143461779371823181262876) (1285759881768041378188017) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (350661785936738557687641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3857279645304124134564051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1798710859455751059289 : Int) * (1 : Int) * (3857279645304124134564051 : Int) = (1798710859455751059289 : Int) * 350661785936738557687641 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G018082P00LogY ^ 2) * q11EdgeS002G018082P00LogH5) = N3.frac (1798710859455751059289) (3857279645304124134564051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3857279645304124134564051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1285759881768041378188017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3857279645304124134564051 + (1798710859455751059289 : Int) * 9) * (1285759881768041378188017 : Int) = (143461779371823181262876 : Int) * 9 * 3857279645304124134564051 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G018082P00LogY ^ 2) * q11EdgeS002G018082P00LogH5)) = N3.frac (143461779371823181262876) (1285759881768041378188017) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1285759881768041378188017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1285759881768041378188017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (143461779371823181262876 : Int) * 1285759881768041378188017 = (143461779371823181262876 : Int) * 1285759881768041378188017 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G018082P00LogY ^ 2) * q11EdgeS002G018082P00LogH5)) = q11EdgeS002G018082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082P00LogY ^ 2) 4 1 q11EdgeS002G018082P00LogH5 q11EdgeS002G018082P00LogH4 q11EdgeS002G018082P00LogH5_exact hBridge32
theorem q11EdgeS002G018082P00LogH3_exact : hsum (q11EdgeS002G018082P00LogY ^ 2) 3 3 = q11EdgeS002G018082P00LogH3 := by
  have hBridge1 : q11EdgeS002G018082P00LogY = N3.frac (42411211483) (592167025371) := rfl
  have hInt2 : (592167025371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (592167025371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (350661785936738557687641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42411211483 : Int) * (42411211483 : Int) * (350661785936738557687641 : Int) = (1798710859455751059289 : Int) * 592167025371 * 592167025371 := rfl
  have hBridge6 : (q11EdgeS002G018082P00LogY * q11EdgeS002G018082P00LogY) = N3.frac (1798710859455751059289) (350661785936738557687641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P00LogY ^ 2) = (q11EdgeS002G018082P00LogY * q11EdgeS002G018082P00LogY) := pow_two q11EdgeS002G018082P00LogY
  have hBridge8 : (q11EdgeS002G018082P00LogY ^ 2) = N3.frac (1798710859455751059289) (350661785936738557687641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P00LogH3 = N3.frac (452673180249901806698068582339748779766449784045) (3156067994986138419665079049065359424270386385279) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082P00LogH4 = N3.frac (143461779371823181262876) (1285759881768041378188017) := rfl
  have hInt19 : (350661785936738557687641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1285759881768041378188017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (450866856426591202809297007009337060610055197897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1798710859455751059289 : Int) * (143461779371823181262876 : Int) * (450866856426591202809297007009337060610055197897 : Int) = (258046260472943412681653618630245593770655164 : Int) * 350661785936738557687641 * 1285759881768041378188017 := rfl
  have hBridge23 : ((q11EdgeS002G018082P00LogY ^ 2) * q11EdgeS002G018082P00LogH4) = N3.frac (258046260472943412681653618630245593770655164) (450866856426591202809297007009337060610055197897) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (450866856426591202809297007009337060610055197897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3156067994986138419665079049065359424270386385279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 450866856426591202809297007009337060610055197897 + (258046260472943412681653618630245593770655164 : Int) * 7) * (3156067994986138419665079049065359424270386385279 : Int) = (452673180249901806698068582339748779766449784045 : Int) * 7 * 450866856426591202809297007009337060610055197897 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G018082P00LogY ^ 2) * q11EdgeS002G018082P00LogH4)) = N3.frac (452673180249901806698068582339748779766449784045) (3156067994986138419665079049065359424270386385279) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3156067994986138419665079049065359424270386385279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3156067994986138419665079049065359424270386385279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (452673180249901806698068582339748779766449784045 : Int) * 3156067994986138419665079049065359424270386385279 = (452673180249901806698068582339748779766449784045 : Int) * 3156067994986138419665079049065359424270386385279 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G018082P00LogY ^ 2) * q11EdgeS002G018082P00LogH4)) = q11EdgeS002G018082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082P00LogY ^ 2) 3 2 q11EdgeS002G018082P00LogH4 q11EdgeS002G018082P00LogH3 q11EdgeS002G018082P00LogH4_exact hBridge32
theorem q11EdgeS002G018082P00LogH2_exact : hsum (q11EdgeS002G018082P00LogY ^ 2) 2 4 = q11EdgeS002G018082P00LogH2 := by
  have hBridge1 : q11EdgeS002G018082P00LogY = N3.frac (42411211483) (592167025371) := rfl
  have hInt2 : (592167025371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (592167025371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (350661785936738557687641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42411211483 : Int) * (42411211483 : Int) * (350661785936738557687641 : Int) = (1798710859455751059289 : Int) * 592167025371 * 592167025371 := rfl
  have hBridge6 : (q11EdgeS002G018082P00LogY * q11EdgeS002G018082P00LogY) = N3.frac (1798710859455751059289) (350661785936738557687641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P00LogY ^ 2) = (q11EdgeS002G018082P00LogY * q11EdgeS002G018082P00LogY) := pow_two q11EdgeS002G018082P00LogY
  have hBridge8 : (q11EdgeS002G018082P00LogY ^ 2) = N3.frac (1798710859455751059289) (350661785936738557687641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P00LogH2 = N3.frac (1110783580485120275058286752268561905277005739331920458777190936968856864) (5533562198298104650421380059454756490652788103286886016292046333813184195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082P00LogH3 = N3.frac (452673180249901806698068582339748779766449784045) (3156067994986138419665079049065359424270386385279) := rfl
  have hInt19 : (350661785936738557687641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3156067994986138419665079049065359424270386385279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1106712439659620930084276011890951298130557620657377203258409266762636839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1798710859455751059289 : Int) * (452673180249901806698068582339748779766449784045 : Int) * (1106712439659620930084276011890951298130557620657377203258409266762636839 : Int) = (814228165099868994802148075522121429289623734908651103756334041244005 : Int) * 350661785936738557687641 * 3156067994986138419665079049065359424270386385279 := rfl
  have hBridge23 : ((q11EdgeS002G018082P00LogY ^ 2) * q11EdgeS002G018082P00LogH3) = N3.frac (814228165099868994802148075522121429289623734908651103756334041244005) (1106712439659620930084276011890951298130557620657377203258409266762636839) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1106712439659620930084276011890951298130557620657377203258409266762636839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5533562198298104650421380059454756490652788103286886016292046333813184195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1106712439659620930084276011890951298130557620657377203258409266762636839 + (814228165099868994802148075522121429289623734908651103756334041244005 : Int) * 5) * (5533562198298104650421380059454756490652788103286886016292046333813184195 : Int) = (1110783580485120275058286752268561905277005739331920458777190936968856864 : Int) * 5 * 1106712439659620930084276011890951298130557620657377203258409266762636839 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G018082P00LogY ^ 2) * q11EdgeS002G018082P00LogH3)) = N3.frac (1110783580485120275058286752268561905277005739331920458777190936968856864) (5533562198298104650421380059454756490652788103286886016292046333813184195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5533562198298104650421380059454756490652788103286886016292046333813184195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5533562198298104650421380059454756490652788103286886016292046333813184195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1110783580485120275058286752268561905277005739331920458777190936968856864 : Int) * 5533562198298104650421380059454756490652788103286886016292046333813184195 = (1110783580485120275058286752268561905277005739331920458777190936968856864 : Int) * 5533562198298104650421380059454756490652788103286886016292046333813184195 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G018082P00LogY ^ 2) * q11EdgeS002G018082P00LogH3)) = q11EdgeS002G018082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082P00LogY ^ 2) 2 3 q11EdgeS002G018082P00LogH3 q11EdgeS002G018082P00LogH2 q11EdgeS002G018082P00LogH3_exact hBridge32
theorem q11EdgeS002G018082P00LogH1_exact : hsum (q11EdgeS002G018082P00LogY ^ 2) 1 5 = q11EdgeS002G018082P00LogH1 := by
  have hBridge1 : q11EdgeS002G018082P00LogY = N3.frac (42411211483) (592167025371) := rfl
  have hInt2 : (592167025371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (592167025371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (350661785936738557687641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42411211483 : Int) * (42411211483 : Int) * (350661785936738557687641 : Int) = (1798710859455751059289 : Int) * 592167025371 * 592167025371 := rfl
  have hBridge6 : (q11EdgeS002G018082P00LogY * q11EdgeS002G018082P00LogY) = N3.frac (1798710859455751059289) (350661785936738557687641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P00LogY ^ 2) = (q11EdgeS002G018082P00LogY * q11EdgeS002G018082P00LogY) := pow_two q11EdgeS002G018082P00LogY
  have hBridge8 : (q11EdgeS002G018082P00LogY ^ 2) = N3.frac (1798710859455751059289) (350661785936738557687641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P00LogH1 = N3.frac (648800912837803197567508923487245362588657225181600563330270276151708858611538712598950887954361) (1940408803047238411342180783482431016515273498829348741453206476774824586794869578429138408033995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082P00LogH2 = N3.frac (1110783580485120275058286752268561905277005739331920458777190936968856864) (5533562198298104650421380059454756490652788103286886016292046333813184195) := rfl
  have hInt19 : (350661785936738557687641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5533562198298104650421380059454756490652788103286886016292046333813184195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1940408803047238411342180783482431016515273498829348741453206476774824586794869578429138408033995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1798710859455751059289 : Int) * (1110783580485120275058286752268561905277005739331920458777190936968856864 : Int) * (1940408803047238411342180783482431016515273498829348741453206476774824586794869578429138408033995 : Int) = (1997978488723727120115328993101690416899392238484316179201450560100663013248853122571418609696 : Int) * 350661785936738557687641 * 5533562198298104650421380059454756490652788103286886016292046333813184195 := rfl
  have hBridge23 : ((q11EdgeS002G018082P00LogY ^ 2) * q11EdgeS002G018082P00LogH2) = N3.frac (1997978488723727120115328993101690416899392238484316179201450560100663013248853122571418609696) (1940408803047238411342180783482431016515273498829348741453206476774824586794869578429138408033995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1940408803047238411342180783482431016515273498829348741453206476774824586794869578429138408033995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1940408803047238411342180783482431016515273498829348741453206476774824586794869578429138408033995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1940408803047238411342180783482431016515273498829348741453206476774824586794869578429138408033995 + (1997978488723727120115328993101690416899392238484316179201450560100663013248853122571418609696 : Int) * 3) * (1940408803047238411342180783482431016515273498829348741453206476774824586794869578429138408033995 : Int) = (648800912837803197567508923487245362588657225181600563330270276151708858611538712598950887954361 : Int) * 3 * 1940408803047238411342180783482431016515273498829348741453206476774824586794869578429138408033995 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G018082P00LogY ^ 2) * q11EdgeS002G018082P00LogH2)) = N3.frac (648800912837803197567508923487245362588657225181600563330270276151708858611538712598950887954361) (1940408803047238411342180783482431016515273498829348741453206476774824586794869578429138408033995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1940408803047238411342180783482431016515273498829348741453206476774824586794869578429138408033995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1940408803047238411342180783482431016515273498829348741453206476774824586794869578429138408033995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (648800912837803197567508923487245362588657225181600563330270276151708858611538712598950887954361 : Int) * 1940408803047238411342180783482431016515273498829348741453206476774824586794869578429138408033995 = (648800912837803197567508923487245362588657225181600563330270276151708858611538712598950887954361 : Int) * 1940408803047238411342180783482431016515273498829348741453206476774824586794869578429138408033995 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G018082P00LogY ^ 2) * q11EdgeS002G018082P00LogH2)) = q11EdgeS002G018082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082P00LogY ^ 2) 1 4 q11EdgeS002G018082P00LogH2 q11EdgeS002G018082P00LogH1 q11EdgeS002G018082P00LogH2_exact hBridge32
theorem q11EdgeS002G018082P00LogH0_exact : hsum (q11EdgeS002G018082P00LogY ^ 2) 0 6 = q11EdgeS002G018082P00LogH0 := by
  have hBridge1 : q11EdgeS002G018082P00LogY = N3.frac (42411211483) (592167025371) := rfl
  have hInt2 : (592167025371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (592167025371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (350661785936738557687641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42411211483 : Int) * (42411211483 : Int) * (350661785936738557687641 : Int) = (1798710859455751059289 : Int) * 592167025371 * 592167025371 := rfl
  have hBridge6 : (q11EdgeS002G018082P00LogY * q11EdgeS002G018082P00LogY) = N3.frac (1798710859455751059289) (350661785936738557687641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P00LogY ^ 2) = (q11EdgeS002G018082P00LogY * q11EdgeS002G018082P00LogY) := pow_two q11EdgeS002G018082P00LogY
  have hBridge8 : (q11EdgeS002G018082P00LogY ^ 2) = N3.frac (1798710859455751059289) (350661785936738557687641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082P00LogH0 = N3.frac (681594221571459964953148420993091717078474568486941039048624702657825205929409829684254054734575782881229233460156465124) (680427216323913804132685321340500705156820686259897652446809390446575948666103947472423707762379378256707847284119355795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082P00LogH1 = N3.frac (648800912837803197567508923487245362588657225181600563330270276151708858611538712598950887954361) (1940408803047238411342180783482431016515273498829348741453206476774824586794869578429138408033995) := rfl
  have hInt19 : (350661785936738557687641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1940408803047238411342180783482431016515273498829348741453206476774824586794869578429138408033995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (680427216323913804132685321340500705156820686259897652446809390446575948666103947472423707762379378256707847284119355795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1798710859455751059289 : Int) * (648800912837803197567508923487245362588657225181600563330270276151708858611538712598950887954361 : Int) * (680427216323913804132685321340500705156820686259897652446809390446575948666103947472423707762379378256707847284119355795 : Int) = (1167005247546160820463099652591011921653882227043386601815312211249257263305882211830346972196404624521386176037109329 : Int) * 350661785936738557687641 * 1940408803047238411342180783482431016515273498829348741453206476774824586794869578429138408033995 := rfl
  have hBridge23 : ((q11EdgeS002G018082P00LogY ^ 2) * q11EdgeS002G018082P00LogH1) = N3.frac (1167005247546160820463099652591011921653882227043386601815312211249257263305882211830346972196404624521386176037109329) (680427216323913804132685321340500705156820686259897652446809390446575948666103947472423707762379378256707847284119355795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (680427216323913804132685321340500705156820686259897652446809390446575948666103947472423707762379378256707847284119355795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (680427216323913804132685321340500705156820686259897652446809390446575948666103947472423707762379378256707847284119355795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 680427216323913804132685321340500705156820686259897652446809390446575948666103947472423707762379378256707847284119355795 + (1167005247546160820463099652591011921653882227043386601815312211249257263305882211830346972196404624521386176037109329 : Int) * 1) * (680427216323913804132685321340500705156820686259897652446809390446575948666103947472423707762379378256707847284119355795 : Int) = (681594221571459964953148420993091717078474568486941039048624702657825205929409829684254054734575782881229233460156465124 : Int) * 1 * 680427216323913804132685321340500705156820686259897652446809390446575948666103947472423707762379378256707847284119355795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G018082P00LogY ^ 2) * q11EdgeS002G018082P00LogH1)) = N3.frac (681594221571459964953148420993091717078474568486941039048624702657825205929409829684254054734575782881229233460156465124) (680427216323913804132685321340500705156820686259897652446809390446575948666103947472423707762379378256707847284119355795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (680427216323913804132685321340500705156820686259897652446809390446575948666103947472423707762379378256707847284119355795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (680427216323913804132685321340500705156820686259897652446809390446575948666103947472423707762379378256707847284119355795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (681594221571459964953148420993091717078474568486941039048624702657825205929409829684254054734575782881229233460156465124 : Int) * 680427216323913804132685321340500705156820686259897652446809390446575948666103947472423707762379378256707847284119355795 = (681594221571459964953148420993091717078474568486941039048624702657825205929409829684254054734575782881229233460156465124 : Int) * 680427216323913804132685321340500705156820686259897652446809390446575948666103947472423707762379378256707847284119355795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G018082P00LogY ^ 2) * q11EdgeS002G018082P00LogH1)) = q11EdgeS002G018082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082P00LogY ^ 2) 0 5 q11EdgeS002G018082P00LogH1 q11EdgeS002G018082P00LogH0 q11EdgeS002G018082P00LogH1_exact hBridge32
theorem q11EdgeS002G018082P00LogP0_exact : (q11EdgeS002G018082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G018082P00LogP0 := by
  have hBridge1 : q11EdgeS002G018082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G018082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G018082P00LogP1_exact : (q11EdgeS002G018082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G018082P00LogP1 := by
  have hBridge1 : q11EdgeS002G018082P00LogP1 = N3.frac (1798710859455751059289) (350661785936738557687641) := rfl
  have hBridge2 : q11EdgeS002G018082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G018082P00LogY = N3.frac (42411211483) (592167025371) := rfl
  have hInt4 : (592167025371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (592167025371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (350661785936738557687641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (42411211483 : Int) * (42411211483 : Int) * (350661785936738557687641 : Int) = (1798710859455751059289 : Int) * 592167025371 * 592167025371 := rfl
  have hBridge8 : (q11EdgeS002G018082P00LogY * q11EdgeS002G018082P00LogY) = N3.frac (1798710859455751059289) (350661785936738557687641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P00LogY ^ 2) = (q11EdgeS002G018082P00LogY * q11EdgeS002G018082P00LogY) := pow_two q11EdgeS002G018082P00LogY
  have hBridge10 : (q11EdgeS002G018082P00LogY ^ 2) = N3.frac (1798710859455751059289) (350661785936738557687641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (350661785936738557687641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (350661785936738557687641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1798710859455751059289 : Int) * (350661785936738557687641 : Int) = (1798710859455751059289 : Int) * 1 * 350661785936738557687641 := rfl
  have hBridge15 : (q11EdgeS002G018082P00LogP0 * (q11EdgeS002G018082P00LogY ^ 2)) = N3.frac (1798710859455751059289) (350661785936738557687641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (350661785936738557687641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (350661785936738557687641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1798710859455751059289 : Int) * 350661785936738557687641 = (1798710859455751059289 : Int) * 350661785936738557687641 := rfl
  have hBridge19 : (q11EdgeS002G018082P00LogP0 * (q11EdgeS002G018082P00LogY ^ 2)) = q11EdgeS002G018082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P00LogY ^ 2) 0 q11EdgeS002G018082P00LogP0 q11EdgeS002G018082P00LogP1 q11EdgeS002G018082P00LogP0_exact hBridge19
theorem q11EdgeS002G018082P00LogP2_exact : (q11EdgeS002G018082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G018082P00LogP2 := by
  have hBridge1 : q11EdgeS002G018082P00LogP2 = N3.frac (3235360755924046639895463266545045593185521) (122963688116343055311626456457091925620924144881) := rfl
  have hBridge2 : q11EdgeS002G018082P00LogP1 = N3.frac (1798710859455751059289) (350661785936738557687641) := rfl
  have hBridge3 : q11EdgeS002G018082P00LogY = N3.frac (42411211483) (592167025371) := rfl
  have hInt4 : (592167025371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (592167025371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (350661785936738557687641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (42411211483 : Int) * (42411211483 : Int) * (350661785936738557687641 : Int) = (1798710859455751059289 : Int) * 592167025371 * 592167025371 := rfl
  have hBridge8 : (q11EdgeS002G018082P00LogY * q11EdgeS002G018082P00LogY) = N3.frac (1798710859455751059289) (350661785936738557687641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P00LogY ^ 2) = (q11EdgeS002G018082P00LogY * q11EdgeS002G018082P00LogY) := pow_two q11EdgeS002G018082P00LogY
  have hBridge10 : (q11EdgeS002G018082P00LogY ^ 2) = N3.frac (1798710859455751059289) (350661785936738557687641) := hBridge9.trans hBridge8
  have hInt11 : (350661785936738557687641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (350661785936738557687641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (122963688116343055311626456457091925620924144881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1798710859455751059289 : Int) * (1798710859455751059289 : Int) * (122963688116343055311626456457091925620924144881 : Int) = (3235360755924046639895463266545045593185521 : Int) * 350661785936738557687641 * 350661785936738557687641 := rfl
  have hBridge15 : (q11EdgeS002G018082P00LogP1 * (q11EdgeS002G018082P00LogY ^ 2)) = N3.frac (3235360755924046639895463266545045593185521) (122963688116343055311626456457091925620924144881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (122963688116343055311626456457091925620924144881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (122963688116343055311626456457091925620924144881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3235360755924046639895463266545045593185521 : Int) * 122963688116343055311626456457091925620924144881 = (3235360755924046639895463266545045593185521 : Int) * 122963688116343055311626456457091925620924144881 := rfl
  have hBridge19 : (q11EdgeS002G018082P00LogP1 * (q11EdgeS002G018082P00LogY ^ 2)) = q11EdgeS002G018082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P00LogY ^ 2) 1 q11EdgeS002G018082P00LogP1 q11EdgeS002G018082P00LogP2 q11EdgeS002G018082P00LogP1_exact hBridge19
theorem q11EdgeS002G018082P00LogP3_exact : (q11EdgeS002G018082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G018082P00LogP3 := by
  have hBridge1 : q11EdgeS002G018082P00LogP3 = N3.frac (5819478525937550362096876440529983433066185708601641555647354569) (43118666480244971301984779684063037589502244960677033893184776627115721) := rfl
  have hBridge2 : q11EdgeS002G018082P00LogP2 = N3.frac (3235360755924046639895463266545045593185521) (122963688116343055311626456457091925620924144881) := rfl
  have hBridge3 : q11EdgeS002G018082P00LogY = N3.frac (42411211483) (592167025371) := rfl
  have hInt4 : (592167025371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (592167025371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (350661785936738557687641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (42411211483 : Int) * (42411211483 : Int) * (350661785936738557687641 : Int) = (1798710859455751059289 : Int) * 592167025371 * 592167025371 := rfl
  have hBridge8 : (q11EdgeS002G018082P00LogY * q11EdgeS002G018082P00LogY) = N3.frac (1798710859455751059289) (350661785936738557687641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P00LogY ^ 2) = (q11EdgeS002G018082P00LogY * q11EdgeS002G018082P00LogY) := pow_two q11EdgeS002G018082P00LogY
  have hBridge10 : (q11EdgeS002G018082P00LogY ^ 2) = N3.frac (1798710859455751059289) (350661785936738557687641) := hBridge9.trans hBridge8
  have hInt11 : (122963688116343055311626456457091925620924144881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (350661785936738557687641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43118666480244971301984779684063037589502244960677033893184776627115721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3235360755924046639895463266545045593185521 : Int) * (1798710859455751059289 : Int) * (43118666480244971301984779684063037589502244960677033893184776627115721 : Int) = (5819478525937550362096876440529983433066185708601641555647354569 : Int) * 122963688116343055311626456457091925620924144881 * 350661785936738557687641 := rfl
  have hBridge15 : (q11EdgeS002G018082P00LogP2 * (q11EdgeS002G018082P00LogY ^ 2)) = N3.frac (5819478525937550362096876440529983433066185708601641555647354569) (43118666480244971301984779684063037589502244960677033893184776627115721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (43118666480244971301984779684063037589502244960677033893184776627115721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (43118666480244971301984779684063037589502244960677033893184776627115721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5819478525937550362096876440529983433066185708601641555647354569 : Int) * 43118666480244971301984779684063037589502244960677033893184776627115721 = (5819478525937550362096876440529983433066185708601641555647354569 : Int) * 43118666480244971301984779684063037589502244960677033893184776627115721 := rfl
  have hBridge19 : (q11EdgeS002G018082P00LogP2 * (q11EdgeS002G018082P00LogY ^ 2)) = q11EdgeS002G018082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P00LogY ^ 2) 2 q11EdgeS002G018082P00LogP2 q11EdgeS002G018082P00LogP3 q11EdgeS002G018082P00LogP2_exact hBridge19
theorem q11EdgeS002G018082P00LogP4_exact : (q11EdgeS002G018082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G018082P00LogP4 := by
  have hBridge1 : q11EdgeS002G018082P00LogP4 = N3.frac (10467559220973418494868660502949985869155935661957917337310540655794128455952324041441) (15120068595173286322146863247915046881937196094774146037297712806037594182817165546201078504161) := rfl
  have hBridge2 : q11EdgeS002G018082P00LogP3 = N3.frac (5819478525937550362096876440529983433066185708601641555647354569) (43118666480244971301984779684063037589502244960677033893184776627115721) := rfl
  have hBridge3 : q11EdgeS002G018082P00LogY = N3.frac (42411211483) (592167025371) := rfl
  have hInt4 : (592167025371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (592167025371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (350661785936738557687641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (42411211483 : Int) * (42411211483 : Int) * (350661785936738557687641 : Int) = (1798710859455751059289 : Int) * 592167025371 * 592167025371 := rfl
  have hBridge8 : (q11EdgeS002G018082P00LogY * q11EdgeS002G018082P00LogY) = N3.frac (1798710859455751059289) (350661785936738557687641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P00LogY ^ 2) = (q11EdgeS002G018082P00LogY * q11EdgeS002G018082P00LogY) := pow_two q11EdgeS002G018082P00LogY
  have hBridge10 : (q11EdgeS002G018082P00LogY ^ 2) = N3.frac (1798710859455751059289) (350661785936738557687641) := hBridge9.trans hBridge8
  have hInt11 : (43118666480244971301984779684063037589502244960677033893184776627115721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (350661785936738557687641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15120068595173286322146863247915046881937196094774146037297712806037594182817165546201078504161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5819478525937550362096876440529983433066185708601641555647354569 : Int) * (1798710859455751059289 : Int) * (15120068595173286322146863247915046881937196094774146037297712806037594182817165546201078504161 : Int) = (10467559220973418494868660502949985869155935661957917337310540655794128455952324041441 : Int) * 43118666480244971301984779684063037589502244960677033893184776627115721 * 350661785936738557687641 := rfl
  have hBridge15 : (q11EdgeS002G018082P00LogP3 * (q11EdgeS002G018082P00LogY ^ 2)) = N3.frac (10467559220973418494868660502949985869155935661957917337310540655794128455952324041441) (15120068595173286322146863247915046881937196094774146037297712806037594182817165546201078504161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15120068595173286322146863247915046881937196094774146037297712806037594182817165546201078504161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15120068595173286322146863247915046881937196094774146037297712806037594182817165546201078504161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10467559220973418494868660502949985869155935661957917337310540655794128455952324041441 : Int) * 15120068595173286322146863247915046881937196094774146037297712806037594182817165546201078504161 = (10467559220973418494868660502949985869155935661957917337310540655794128455952324041441 : Int) * 15120068595173286322146863247915046881937196094774146037297712806037594182817165546201078504161 := rfl
  have hBridge19 : (q11EdgeS002G018082P00LogP3 * (q11EdgeS002G018082P00LogY ^ 2)) = q11EdgeS002G018082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P00LogY ^ 2) 3 q11EdgeS002G018082P00LogP3 q11EdgeS002G018082P00LogP4 q11EdgeS002G018082P00LogP3_exact hBridge19
theorem q11EdgeS002G018082P00LogP5_exact : (q11EdgeS002G018082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G018082P00LogP5 := by
  have hBridge1 : q11EdgeS002G018082P00LogP5 = N3.frac (18828112442761069600200670530188437151895306208724458145904087578957457348385823218933502366987117283995449) (5302030257069458214020924581874031468754446905921280408676436808674617781813796993291613307239319830571749459356774201) := rfl
  have hBridge2 : q11EdgeS002G018082P00LogP4 = N3.frac (10467559220973418494868660502949985869155935661957917337310540655794128455952324041441) (15120068595173286322146863247915046881937196094774146037297712806037594182817165546201078504161) := rfl
  have hBridge3 : q11EdgeS002G018082P00LogY = N3.frac (42411211483) (592167025371) := rfl
  have hInt4 : (592167025371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (592167025371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (350661785936738557687641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (42411211483 : Int) * (42411211483 : Int) * (350661785936738557687641 : Int) = (1798710859455751059289 : Int) * 592167025371 * 592167025371 := rfl
  have hBridge8 : (q11EdgeS002G018082P00LogY * q11EdgeS002G018082P00LogY) = N3.frac (1798710859455751059289) (350661785936738557687641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P00LogY ^ 2) = (q11EdgeS002G018082P00LogY * q11EdgeS002G018082P00LogY) := pow_two q11EdgeS002G018082P00LogY
  have hBridge10 : (q11EdgeS002G018082P00LogY ^ 2) = N3.frac (1798710859455751059289) (350661785936738557687641) := hBridge9.trans hBridge8
  have hInt11 : (15120068595173286322146863247915046881937196094774146037297712806037594182817165546201078504161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (350661785936738557687641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5302030257069458214020924581874031468754446905921280408676436808674617781813796993291613307239319830571749459356774201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10467559220973418494868660502949985869155935661957917337310540655794128455952324041441 : Int) * (1798710859455751059289 : Int) * (5302030257069458214020924581874031468754446905921280408676436808674617781813796993291613307239319830571749459356774201 : Int) = (18828112442761069600200670530188437151895306208724458145904087578957457348385823218933502366987117283995449 : Int) * 15120068595173286322146863247915046881937196094774146037297712806037594182817165546201078504161 * 350661785936738557687641 := rfl
  have hBridge15 : (q11EdgeS002G018082P00LogP4 * (q11EdgeS002G018082P00LogY ^ 2)) = N3.frac (18828112442761069600200670530188437151895306208724458145904087578957457348385823218933502366987117283995449) (5302030257069458214020924581874031468754446905921280408676436808674617781813796993291613307239319830571749459356774201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5302030257069458214020924581874031468754446905921280408676436808674617781813796993291613307239319830571749459356774201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5302030257069458214020924581874031468754446905921280408676436808674617781813796993291613307239319830571749459356774201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18828112442761069600200670530188437151895306208724458145904087578957457348385823218933502366987117283995449 : Int) * 5302030257069458214020924581874031468754446905921280408676436808674617781813796993291613307239319830571749459356774201 = (18828112442761069600200670530188437151895306208724458145904087578957457348385823218933502366987117283995449 : Int) * 5302030257069458214020924581874031468754446905921280408676436808674617781813796993291613307239319830571749459356774201 := rfl
  have hBridge19 : (q11EdgeS002G018082P00LogP4 * (q11EdgeS002G018082P00LogY ^ 2)) = q11EdgeS002G018082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P00LogY ^ 2) 4 q11EdgeS002G018082P00LogP4 q11EdgeS002G018082P00LogP5 q11EdgeS002G018082P00LogP4_exact hBridge19
theorem q11EdgeS002G018082P00LogP6_exact : (q11EdgeS002G018082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G018082P00LogP6 := by
  have hBridge1 : q11EdgeS002G018082P00LogP6 = N3.frac (33866330313848284022536493511953340542454585193518491404581879034276131262275814958342901152701166436434368548478097528005175761) (1859219399034601262134966165405583896357677272936155312783600409220095833125786818311890032137439021863583613945449594302191968201119525349841) := rfl
  have hBridge2 : q11EdgeS002G018082P00LogP5 = N3.frac (18828112442761069600200670530188437151895306208724458145904087578957457348385823218933502366987117283995449) (5302030257069458214020924581874031468754446905921280408676436808674617781813796993291613307239319830571749459356774201) := rfl
  have hBridge3 : q11EdgeS002G018082P00LogY = N3.frac (42411211483) (592167025371) := rfl
  have hInt4 : (592167025371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (592167025371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (350661785936738557687641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (42411211483 : Int) * (42411211483 : Int) * (350661785936738557687641 : Int) = (1798710859455751059289 : Int) * 592167025371 * 592167025371 := rfl
  have hBridge8 : (q11EdgeS002G018082P00LogY * q11EdgeS002G018082P00LogY) = N3.frac (1798710859455751059289) (350661785936738557687641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P00LogY ^ 2) = (q11EdgeS002G018082P00LogY * q11EdgeS002G018082P00LogY) := pow_two q11EdgeS002G018082P00LogY
  have hBridge10 : (q11EdgeS002G018082P00LogY ^ 2) = N3.frac (1798710859455751059289) (350661785936738557687641) := hBridge9.trans hBridge8
  have hInt11 : (5302030257069458214020924581874031468754446905921280408676436808674617781813796993291613307239319830571749459356774201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (350661785936738557687641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1859219399034601262134966165405583896357677272936155312783600409220095833125786818311890032137439021863583613945449594302191968201119525349841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18828112442761069600200670530188437151895306208724458145904087578957457348385823218933502366987117283995449 : Int) * (1798710859455751059289 : Int) * (1859219399034601262134966165405583896357677272936155312783600409220095833125786818311890032137439021863583613945449594302191968201119525349841 : Int) = (33866330313848284022536493511953340542454585193518491404581879034276131262275814958342901152701166436434368548478097528005175761 : Int) * 5302030257069458214020924581874031468754446905921280408676436808674617781813796993291613307239319830571749459356774201 * 350661785936738557687641 := rfl
  have hBridge15 : (q11EdgeS002G018082P00LogP5 * (q11EdgeS002G018082P00LogY ^ 2)) = N3.frac (33866330313848284022536493511953340542454585193518491404581879034276131262275814958342901152701166436434368548478097528005175761) (1859219399034601262134966165405583896357677272936155312783600409220095833125786818311890032137439021863583613945449594302191968201119525349841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1859219399034601262134966165405583896357677272936155312783600409220095833125786818311890032137439021863583613945449594302191968201119525349841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1859219399034601262134966165405583896357677272936155312783600409220095833125786818311890032137439021863583613945449594302191968201119525349841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33866330313848284022536493511953340542454585193518491404581879034276131262275814958342901152701166436434368548478097528005175761 : Int) * 1859219399034601262134966165405583896357677272936155312783600409220095833125786818311890032137439021863583613945449594302191968201119525349841 = (33866330313848284022536493511953340542454585193518491404581879034276131262275814958342901152701166436434368548478097528005175761 : Int) * 1859219399034601262134966165405583896357677272936155312783600409220095833125786818311890032137439021863583613945449594302191968201119525349841 := rfl
  have hBridge19 : (q11EdgeS002G018082P00LogP5 * (q11EdgeS002G018082P00LogY ^ 2)) = q11EdgeS002G018082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P00LogY ^ 2) 5 q11EdgeS002G018082P00LogP5 q11EdgeS002G018082P00LogP6 q11EdgeS002G018082P00LogP5_exact hBridge19
def q11EdgeS002G018082P00LogPositive : QI := ⟨((1682011712145 : Rat) / 1099511627776), ((841005856073 : Rat) / 549755813888)⟩
theorem q11EdgeS002G018082P00LogPositive_exact : logPos q11EdgeS002G018082P00LogArgument q11EdgeS002G018082P00LogK = q11EdgeS002G018082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G018082P00LogArgument q11EdgeS002G018082P00LogK q11EdgeS002G018082P00LogDown q11EdgeS002G018082P00LogUp q11EdgeS002G018082P00LogY q11EdgeS002G018082P00LogH0 q11EdgeS002G018082P00LogP6 q11EdgeS002G018082P00LogPositive
    q11EdgeS002G018082P00LogDown_exact q11EdgeS002G018082P00LogUp_exact q11EdgeS002G018082P00LogY_exact q11EdgeS002G018082P00LogH0_exact q11EdgeS002G018082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082P00LogDown = N3.frac (317289118427) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G018082P00LogUp = N3.frac (1269156473709) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G018082P00LogY = N3.frac (42411211483) (592167025371) := rfl
  have hBridge7 : q11EdgeS002G018082P00LogH0 = N3.frac (681594221571459964953148420993091717078474568486941039048624702657825205929409829684254054734575782881229233460156465124) (680427216323913804132685321340500705156820686259897652446809390446575948666103947472423707762379378256707847284119355795) := rfl
  have hBridge8 : q11EdgeS002G018082P00LogP6 = N3.frac (33866330313848284022536493511953340542454585193518491404581879034276131262275814958342901152701166436434368548478097528005175761) (1859219399034601262134966165405583896357677272936155312783600409220095833125786818311890032137439021863583613945449594302191968201119525349841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (317289118427 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 317289118426 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G018082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (592167025371 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 592167025370 rfl
  have hInt15 : (0 : Int) * 592167025371 ≤ (42411211483 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42411211483 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G018082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (592167025371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (680427216323913804132685321340500705156820686259897652446809390446575948666103947472423707762379378256707847284119355795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (402926560672001971005856993332599568800442425854162444256333116540578584813839169870625981077386798923467121553629900008449940874945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42411211483 : Int) * (681594221571459964953148420993091717078474568486941039048624702657825205929409829684254054734575782881229233460156465124 : Int) * (402926560672001971005856993332599568800442425854162444256333116540578584813839169870625981077386798923467121553629900008449940874945 : Int) = (28907236676657949170695745869425529695030787831136823730842983384719016993520225856117909830448350960066104091280675696643677818892 : Int) * 592167025371 * 680427216323913804132685321340500705156820686259897652446809390446575948666103947472423707762379378256707847284119355795 := rfl
  have hBridge21 : (q11EdgeS002G018082P00LogY * q11EdgeS002G018082P00LogH0) = N3.frac (28907236676657949170695745869425529695030787831136823730842983384719016993520225856117909830448350960066104091280675696643677818892) (402926560672001971005856993332599568800442425854162444256333116540578584813839169870625981077386798923467121553629900008449940874945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (402926560672001971005856993332599568800442425854162444256333116540578584813839169870625981077386798923467121553629900008449940874945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (402926560672001971005856993332599568800442425854162444256333116540578584813839169870625981077386798923467121553629900008449940874945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (28907236676657949170695745869425529695030787831136823730842983384719016993520225856117909830448350960066104091280675696643677818892 : Int) * (402926560672001971005856993332599568800442425854162444256333116540578584813839169870625981077386798923467121553629900008449940874945 : Int) = (57814473353315898341391491738851059390061575662273647461685966769438033987040451712235819660896701920132208182561351393287355637784 : Int) * 1 * 402926560672001971005856993332599568800442425854162444256333116540578584813839169870625981077386798923467121553629900008449940874945 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G018082P00LogY * q11EdgeS002G018082P00LogH0)) = N3.frac (57814473353315898341391491738851059390061575662273647461685966769438033987040451712235819660896701920132208182561351393287355637784) (402926560672001971005856993332599568800442425854162444256333116540578584813839169870625981077386798923467121553629900008449940874945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (592167025371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1859219399034601262134966165405583896357677272936155312783600409220095833125786818311890032137439021863583613945449594302191968201119525349841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1100968421038378098501545130895954981659505712173414374768322744159362471537649185073634352051692858618858141620214919319147768274664771198442773097816011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42411211483 : Int) * (33866330313848284022536493511953340542454585193518491404581879034276131262275814958342901152701166436434368548478097528005175761 : Int) * (1100968421038378098501545130895954981659505712173414374768322744159362471537649185073634352051692858618858141620214919319147768274664771198442773097816011 : Int) = (1436312097093753337256445164420710514174359352565353219830839786912208808783447328074455616018973646436399480959068332053727024318356463563 : Int) * 592167025371 * 1859219399034601262134966165405583896357677272936155312783600409220095833125786818311890032137439021863583613945449594302191968201119525349841 := rfl
  have hBridge31 : (q11EdgeS002G018082P00LogY * q11EdgeS002G018082P00LogP6) = N3.frac (1436312097093753337256445164420710514174359352565353219830839786912208808783447328074455616018973646436399480959068332053727024318356463563) (1100968421038378098501545130895954981659505712173414374768322744159362471537649185073634352051692858618858141620214919319147768274664771198442773097816011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (592167025371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (592167025371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (350661785936738557687641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (42411211483 : Int) * (42411211483 : Int) * (350661785936738557687641 : Int) = (1798710859455751059289 : Int) * 592167025371 * 592167025371 := rfl
  have hBridge36 : (q11EdgeS002G018082P00LogY * q11EdgeS002G018082P00LogY) = N3.frac (1798710859455751059289) (350661785936738557687641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G018082P00LogY ^ 2) = (q11EdgeS002G018082P00LogY * q11EdgeS002G018082P00LogY) := pow_two q11EdgeS002G018082P00LogY
  have hBridge38 : (q11EdgeS002G018082P00LogY ^ 2) = N3.frac (1798710859455751059289) (350661785936738557687641) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (350661785936738557687641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (350661785936738557687641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 350661785936738557687641 - (1798710859455751059289 : Int) * 1) * (350661785936738557687641 : Int) = (348863075077282806628352 : Int) * 1 * 350661785936738557687641 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G018082P00LogY ^ 2)) = N3.frac (348863075077282806628352) (350661785936738557687641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1100968421038378098501545130895954981659505712173414374768322744159362471537649185073634352051692858618858141620214919319147768274664771198442773097816011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (350661785936738557687641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1095321031062451710272769209707809636470144769894206188201033861581368525202394189861886069133561619461493722987269396949010778788210856316891287877844992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (348863075077282806628352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1436312097093753337256445164420710514174359352565353219830839786912208808783447328074455616018973646436399480959068332053727024318356463563 : Int) * 350661785936738557687641 * (1095321031062451710272769209707809636470144769894206188201033861581368525202394189861886069133561619461493722987269396949010778788210856316891287877844992 : Int) = (1436312097093753337256445164420710514174359352565353219830839786912208808783447328074455616018973646436399480959068332053727024318356463563 : Int) * 1100968421038378098501545130895954981659505712173414374768322744159362471537649185073634352051692858618858141620214919319147768274664771198442773097816011 * (348863075077282806628352 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G018082P00LogY * q11EdgeS002G018082P00LogP6) / ((1 : Rat) - (q11EdgeS002G018082P00LogY ^ 2))) = N3.frac (1436312097093753337256445164420710514174359352565353219830839786912208808783447328074455616018973646436399480959068332053727024318356463563) (1095321031062451710272769209707809636470144769894206188201033861581368525202394189861886069133561619461493722987269396949010778788210856316891287877844992) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1095321031062451710272769209707809636470144769894206188201033861581368525202394189861886069133561619461493722987269396949010778788210856316891287877844992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (547660515531225855136384604853904818235072384947103094100516930790684262601197094930943034566780809730746861493634698474505389394105428158445643938922496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1436312097093753337256445164420710514174359352565353219830839786912208808783447328074455616018973646436399480959068332053727024318356463563 : Int) * (547660515531225855136384604853904818235072384947103094100516930790684262601197094930943034566780809730746861493634698474505389394105428158445643938922496 : Int) = (1436312097093753337256445164420710514174359352565353219830839786912208808783447328074455616018973646436399480959068332053727024318356463563 : Int) * 1 * 1095321031062451710272769209707809636470144769894206188201033861581368525202394189861886069133561619461493722987269396949010778788210856316891287877844992 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G018082P00LogY * q11EdgeS002G018082P00LogP6) / ((1 : Rat) - (q11EdgeS002G018082P00LogY ^ 2)))) = N3.frac (1436312097093753337256445164420710514174359352565353219830839786912208808783447328074455616018973646436399480959068332053727024318356463563) (547660515531225855136384604853904818235072384947103094100516930790684262601197094930943034566780809730746861493634698474505389394105428158445643938922496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G018082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G018082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G018082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G018082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1269156473709 : Int) * 274877906944 - (317289118427 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS002G018082P00LogUp - q11EdgeS002G018082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1269156473708 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (317289118427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1269156473708 : Int) = (1 : Int) * 1099511627776 * (317289118427 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G018082P00LogUp - q11EdgeS002G018082P00LogDown) / q11EdgeS002G018082P00LogDown) = N3.frac (1) (1269156473708) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (402926560672001971005856993332599568800442425854162444256333116540578584813839169870625981077386798923467121553629900008449940874945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (547660515531225855136384604853904818235072384947103094100516930790684262601197094930943034566780809730746861493634698474505389394105428158445643938922496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (210849298479521954227508072868753355020502868204634691228699018354413441101460881548413068308210611746337541675049358912684574916730589841001572916485160960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((57814473353315898341391491738851059390061575662273647461685966769438033987040451712235819660896701920132208182561351393287355637784 : Int) * 547660515531225855136384604853904818235072384947103094100516930790684262601197094930943034566780809730746861493634698474505389394105428158445643938922496 - (1436312097093753337256445164420710514174359352565353219830839786912208808783447328074455616018973646436399480959068332053727024318356463563 : Int) * 402926560672001971005856993332599568800442425854162444256333116540578584813839169870625981077386798923467121553629900008449940874945) * (210849298479521954227508072868753355020502868204634691228699018354413441101460881548413068308210611746337541675049358912684574916730589841001572916485160960 : Int) = (30254002437016562779216955268348520258419840168021684013812509425663577863607542351915695044328408255497723558954647697391594796447097971819782880186806197 : Int) * 402926560672001971005856993332599568800442425854162444256333116540578584813839169870625981077386798923467121553629900008449940874945 * 547660515531225855136384604853904818235072384947103094100516930790684262601197094930943034566780809730746861493634698474505389394105428158445643938922496 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G018082P00LogY * q11EdgeS002G018082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G018082P00LogY * q11EdgeS002G018082P00LogP6) / ((1 : Rat) - (q11EdgeS002G018082P00LogY ^ 2))))) = N3.frac (30254002437016562779216955268348520258419840168021684013812509425663577863607542351915695044328408255497723558954647697391594796447097971819782880186806197) (210849298479521954227508072868753355020502868204634691228699018354413441101460881548413068308210611746337541675049358912684574916730589841001572916485160960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G018082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (210849298479521954227508072868753355020502868204634691228699018354413441101460881548413068308210611746337541675049358912684574916730589841001572916485160960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (20108156059219546721220786368251166822481428928817242739553357921067566023012245325890833693333684134134058158402381793278176776574191078281552592896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((30254002437016562779216955268348520258419840168021684013812509425663577863607542351915695044328408255497723558954647697391594796447097971819782880186806197 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 210849298479521954227508072868753355020502868204634691228699018354413441101460881548413068308210611746337541675049358912684574916730589841001572916485160960) * (20108156059219546721220786368251166822481428928817242739553357921067566023012245325890833693333684134134058158402381793278176776574191078281552592896000000000000000000000 : Int) = (30761069866682298162072770131788573713792763818736528411489459573262755189553007420855640011691189213746061675181597295682835097573231342660638279203035451827061339156389 : Int) * 210849298479521954227508072868753355020502868204634691228699018354413441101460881548413068308210611746337541675049358912684574916730589841001572916485160960 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G018082P00LogY * q11EdgeS002G018082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G018082P00LogY * q11EdgeS002G018082P00LogP6) / ((1 : Rat) - (q11EdgeS002G018082P00LogY ^ 2))))) + ((q11EdgeS002G018082P00LogK : Rat) * L2.lo)) = N3.frac (30761069866682298162072770131788573713792763818736528411489459573262755189553007420855640011691189213746061675181597295682835097573231342660638279203035451827061339156389) (20108156059219546721220786368251166822481428928817242739553357921067566023012245325890833693333684134134058158402381793278176776574191078281552592896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (402926560672001971005856993332599568800442425854162444256333116540578584813839169870625981077386798923467121553629900008449940874945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (547660515531225855136384604853904818235072384947103094100516930790684262601197094930943034566780809730746861493634698474505389394105428158445643938922496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (210849298479521954227508072868753355020502868204634691228699018354413441101460881548413068308210611746337541675049358912684574916730589841001572916485160960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((57814473353315898341391491738851059390061575662273647461685966769438033987040451712235819660896701920132208182561351393287355637784 : Int) * 547660515531225855136384604853904818235072384947103094100516930790684262601197094930943034566780809730746861493634698474505389394105428158445643938922496 + (1436312097093753337256445164420710514174359352565353219830839786912208808783447328074455616018973646436399480959068332053727024318356463563 : Int) * 402926560672001971005856993332599568800442425854162444256333116540578584813839169870625981077386798923467121553629900008449940874945) * (210849298479521954227508072868753355020502868204634691228699018354413441101460881548413068308210611746337541675049358912684574916730589841001572916485160960 : Int) = (30254002437017668739531717458418207721196444115117598270513984747642847610243464752698458298771025586322058168662403724991933279062779341628508014663749707 : Int) * 402926560672001971005856993332599568800442425854162444256333116540578584813839169870625981077386798923467121553629900008449940874945 * 547660515531225855136384604853904818235072384947103094100516930790684262601197094930943034566780809730746861493634698474505389394105428158445643938922496 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G018082P00LogY * q11EdgeS002G018082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G018082P00LogY * q11EdgeS002G018082P00LogP6) / ((1 : Rat) - (q11EdgeS002G018082P00LogY ^ 2))))) = N3.frac (30254002437017668739531717458418207721196444115117598270513984747642847610243464752698458298771025586322058168662403724991933279062779341628508014663749707) (210849298479521954227508072868753355020502868204634691228699018354413441101460881548413068308210611746337541675049358912684574916730589841001572916485160960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (210849298479521954227508072868753355020502868204634691228699018354413441101460881548413068308210611746337541675049358912684574916730589841001572916485160960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1269156473708 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (210849298479521954227508072868753355020502868204634691228699018354413441101460881548413068308210611746337541675049358912684574916730589841001572916485160960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((30254002437017668739531717458418207721196444115117598270513984747642847610243464752698458298771025586322058168662403724991933279062779341628508014663749707 : Int) * 1269156473708 + (1 : Int) * 210849298479521954227508072868753355020502868204634691228699018354413441101460881548413068308210611746337541675049358912684574916730589841001572916485160960) * (210849298479521954227508072868753355020502868204634691228699018354413441101460881548413068308210611746337541675049358912684574916730589841001572916485160960 : Int) = (30254002437183802154006214250256706538234819014189112078773939873743875492780124753853024841119645791740486118728171977216326603602687433120766165140426827 : Int) * 210849298479521954227508072868753355020502868204634691228699018354413441101460881548413068308210611746337541675049358912684574916730589841001572916485160960 * 1269156473708 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G018082P00LogY * q11EdgeS002G018082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G018082P00LogY * q11EdgeS002G018082P00LogP6) / ((1 : Rat) - (q11EdgeS002G018082P00LogY ^ 2))))) + ((q11EdgeS002G018082P00LogUp - q11EdgeS002G018082P00LogDown) / q11EdgeS002G018082P00LogDown)) = N3.frac (30254002437183802154006214250256706538234819014189112078773939873743875492780124753853024841119645791740486118728171977216326603602687433120766165140426827) (210849298479521954227508072868753355020502868204634691228699018354413441101460881548413068308210611746337541675049358912684574916730589841001572916485160960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G018082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (210849298479521954227508072868753355020502868204634691228699018354413441101460881548413068308210611746337541675049358912684574916730589841001572916485160960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (20108156059219546721220786368251166822481428928817242739553357921067566023012245325890833693333684134134058158402381793278176776574191078281552592896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((30254002437183802154006214250256706538234819014189112078773939873743875492780124753853024841119645791740486118728171977216326603602687433120766165140426827 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 210849298479521954227508072868753355020502868204634691228699018354413441101460881548413068308210611746337541675049358912684574916730589841001572916485160960) * (20108156059219546721220786368251166822481428928817242739553357921067566023012245325890833693333684134134058158402381793278176776574191078281552592896000000000000000000000 : Int) = (30761069866698247351755821963879641045895538914857833378893103771154902922443134644695033310698047972609471546892369381189027008365170904421192825062094004538739190435931 : Int) * 210849298479521954227508072868753355020502868204634691228699018354413441101460881548413068308210611746337541675049358912684574916730589841001572916485160960 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G018082P00LogY * q11EdgeS002G018082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G018082P00LogY * q11EdgeS002G018082P00LogP6) / ((1 : Rat) - (q11EdgeS002G018082P00LogY ^ 2))))) + ((q11EdgeS002G018082P00LogUp - q11EdgeS002G018082P00LogDown) / q11EdgeS002G018082P00LogDown)) + ((q11EdgeS002G018082P00LogK : Rat) * L2.hi)) = N3.frac (30761069866698247351755821963879641045895538914857833378893103771154902922443134644695033310698047972609471546892369381189027008365170904421192825062094004538739190435931) (20108156059219546721220786368251166822481428928817242739553357921067566023012245325890833693333684134134058158402381793278176776574191078281552592896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (20108156059219546721220786368251166822481428928817242739553357921067566023012245325890833693333684134134058158402381793278176776574191078281552592896000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1682011712145 : Int) * 20108156059219546721220786368251166822481428928817242739553357921067566023012245325890833693333684134134058158402381793278176776574191078281552592896000000000000000000000 ≤ (30761069866682298162072770131788573713792763818736528411489459573262755189553007420855640011691189213746061675181597295682835097573231342660638279203035451827061339156389 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 391167813808669942907149853639739042894371233833366665823793225363388238777562079211199787696867216811605018152023325795117734282423983799953716687846262439676020260864 rfl
  have hInt114 : (30761069866682298162072770131788573713792763818736528411489459573262755189553007420855640011691189213746061675181597295682835097573231342660638279203035451827061339156389 : Int) * 1099511627776 < ((1682011712145 : Int)+1) * 20108156059219546721220786368251166822481428928817242739553357921067566023012245325890833693333684134134058158402381793278176776574191078281552592896000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19716988245410876778313636514611427779587057694983876073729564695704177784234683246679633905636816917322453140250358467483059042291767094481598876208153737560323979739135 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G018082P00LogY * q11EdgeS002G018082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G018082P00LogY * q11EdgeS002G018082P00LogP6) / ((1 : Rat) - (q11EdgeS002G018082P00LogY ^ 2))))) + ((q11EdgeS002G018082P00LogK : Rat) * L2.lo))) = N3.frac (1682011712145) 1099511627776 := root129_rdn_cert (1682011712145 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (20108156059219546721220786368251166822481428928817242739553357921067566023012245325890833693333684134134058158402381793278176776574191078281552592896000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1682011712146 : Int)-1) * 20108156059219546721220786368251166822481428928817242739553357921067566023012245325890833693333684134134058158402381793278176776574191078281552592896000000000000000000000 < (30761069866698247351755821963879641045895538914857833378893103771154902922443134644695033310698047972609471546892369381189027008365170904421192825062094004538739190435931 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17927487323929175364735626043179565906065259897128819124557015104055225082160800662509157934127722907389954626807348087684366545841837049729863283599459326934944848019455 rfl
  have hInt118 : (30761069866698247351755821963879641045895538914857833378893103771154902922443134644695033310698047972609471546892369381189027008365170904421192825062094004538739190435931 : Int) * 1099511627776 ≤ (1682011712146 : Int) * 20108156059219546721220786368251166822481428928817242739553357921067566023012245325890833693333684134134058158402381793278176776574191078281552592896000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2180668735290371356485160325071600916416169031688423614996342817012340940851444663381675759205961226744103531595033705593810230732354028551689309296540673065055151980544 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G018082P00LogY * q11EdgeS002G018082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G018082P00LogY * q11EdgeS002G018082P00LogP6) / ((1 : Rat) - (q11EdgeS002G018082P00LogY ^ 2))))) + ((q11EdgeS002G018082P00LogUp - q11EdgeS002G018082P00LogDown) / q11EdgeS002G018082P00LogDown)) + ((q11EdgeS002G018082P00LogK : Rat) * L2.hi))) = N3.frac (1682011712146) 1099511627776 := root129_rup_cert (1682011712146 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G018082P00LogPositive.lo = N3.frac (1682011712145) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G018082P00LogPositive.hi = N3.frac (841005856073) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1682011712145 : Int) * 1099511627776 = (1682011712145 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G018082P00LogY * q11EdgeS002G018082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G018082P00LogY * q11EdgeS002G018082P00LogP6) / ((1 : Rat) - (q11EdgeS002G018082P00LogY ^ 2))))) + ((q11EdgeS002G018082P00LogK : Rat) * L2.lo))) = q11EdgeS002G018082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1682011712146 : Int) * 549755813888 = (841005856073 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G018082P00LogY * q11EdgeS002G018082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G018082P00LogY * q11EdgeS002G018082P00LogP6) / ((1 : Rat) - (q11EdgeS002G018082P00LogY ^ 2))))) + ((q11EdgeS002G018082P00LogUp - q11EdgeS002G018082P00LogDown) / q11EdgeS002G018082P00LogDown)) + ((q11EdgeS002G018082P00LogK : Rat) * L2.hi))) = q11EdgeS002G018082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G018082P00LogValue : QI := ⟨((1682011712145 : Rat) / 1099511627776), ((841005856073 : Rat) / 549755813888)⟩
theorem q11EdgeS002G018082P00LogValue_exact : logI q11EdgeS002G018082P00LogArgument = q11EdgeS002G018082P00LogValue := by
  refine q11LogI082_exact q11EdgeS002G018082P00LogArgument q11EdgeS002G018082P00LogK q11EdgeS002G018082P00LogPositive q11EdgeS002G018082P00LogValue q11EdgeS002G018082P00LogK_exact q11EdgeS002G018082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082P00LogArgument = N3.frac (28504777962225345479466584882630992735041) (6173654601676642407004213614276025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6173654601676642407004213614276025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6173654601676642407004213614276024999999 rfl
  have hInt7 : (0 : Int) * 6173654601676642407004213614276025000000 < (28504777962225345479466584882630992735041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28504777962225345479466584882630992735040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G018082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G018082P00LogPositive.lo = N3.frac (1682011712145) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G018082P00LogPositive.hi = N3.frac (841005856073) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G018082P00LogValue.lo = N3.frac (1682011712145) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G018082P00LogValue.hi = N3.frac (841005856073) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1682011712145 : Int) * 1099511627776 = (1682011712145 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G018082P00LogPositive.lo = q11EdgeS002G018082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (841005856073 : Int) * 549755813888 = (841005856073 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G018082P00LogPositive.hi = q11EdgeS002G018082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G018082P00AtanMagnitude : Rat := ((56096539199968938357 : Rat) / 4513960693750000000)
def q11EdgeS002G018082P00AtanReduced : Rat := ((4513960693750000000 : Rat) / 56096539199968938357)
def q11EdgeS002G018082P00AtanRatio : Rat := ((4513960693750000000 : Rat) / 56096539199968938357)
def q11EdgeS002G018082P00AtanDown : Rat := ((88475195455 : Rat) / 1099511627776)
def q11EdgeS002G018082P00AtanUp : Rat := ((1382424929 : Rat) / 17179869184)
def q11EdgeS002G018082P00AtanIndex : Nat := 0
theorem q11EdgeS002G018082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G018082P00AtanArgument = q11EdgeS002G018082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G018082P00AtanArgument = N3.frac (56096539199968938357) (4513960693750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4513960693750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4513960693749999999 rfl
  have hInt5 : (0 : Int) * 4513960693750000000 ≤ (56096539199968938357 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56096539199968938357 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G018082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G018082P00AtanMagnitude = N3.frac (56096539199968938357) (4513960693750000000) := rfl
  have hInt8 : (4513960693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4513960693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (56096539199968938357 : Int) * 4513960693750000000 = (56096539199968938357 : Int) * 4513960693750000000 := rfl
  have hBridge11 : q11EdgeS002G018082P00AtanArgument = q11EdgeS002G018082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G018082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G018082P00AtanMagnitude = q11EdgeS002G018082P00AtanReduced := by
  have hBridge1 : q11EdgeS002G018082P00AtanMagnitude = N3.frac (56096539199968938357) (4513960693750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4513960693750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4513960693749999999 rfl
  have hInt5 : (1 : Int) * 4513960693750000000 < (56096539199968938357 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51582578506218938356 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G018082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4513960693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (56096539199968938357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (56096539199968938357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4513960693750000000 * (56096539199968938357 : Int) = (4513960693750000000 : Int) * 1 * (56096539199968938357 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G018082P00AtanMagnitude) = N3.frac (4513960693750000000) (56096539199968938357) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G018082P00AtanReduced = N3.frac (4513960693750000000) (56096539199968938357) := rfl
  have hInt14 : (56096539199968938357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (56096539199968938357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4513960693750000000 : Int) * 56096539199968938357 = (4513960693750000000 : Int) * 56096539199968938357 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G018082P00AtanMagnitude) = q11EdgeS002G018082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G018082P00AtanIndex_exact : atIdx q11EdgeS002G018082P00AtanReduced = q11EdgeS002G018082P00AtanIndex := by
  have hBridge1 : q11EdgeS002G018082P00AtanReduced = N3.frac (4513960693750000000) (56096539199968938357) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (56096539199968938357 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56096539199968938356 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (4513960693750000000 : Int) * 8 < (1 : Int) * 56096539199968938357 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19984853649968938356 rfl
  have hBridge13 : q11EdgeS002G018082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G018082P00AtanIndex]
theorem q11EdgeS002G018082P00AtanRatio_exact : (q11EdgeS002G018082P00AtanReduced - (q11EdgeS002G018082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G018082P00AtanReduced * ((q11EdgeS002G018082P00AtanIndex : Rat) / 4)) = q11EdgeS002G018082P00AtanRatio := by
  have hBridge1 : q11EdgeS002G018082P00AtanReduced = N3.frac (4513960693750000000) (56096539199968938357) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G018082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G018082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G018082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G018082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (56096539199968938357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (56096539199968938357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4513960693750000000 : Int) * 1 - (0 : Int) * 56096539199968938357) * (56096539199968938357 : Int) = (4513960693750000000 : Int) * 56096539199968938357 * 1 := rfl
  have hBridge16 : (q11EdgeS002G018082P00AtanReduced - ((q11EdgeS002G018082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (4513960693750000000) (56096539199968938357) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (56096539199968938357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4513960693750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 56096539199968938357 * 1 := rfl
  have hBridge22 : (q11EdgeS002G018082P00AtanReduced * ((q11EdgeS002G018082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G018082P00AtanReduced * ((q11EdgeS002G018082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (56096539199968938357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56096539199968938357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (4513960693750000000 : Int) * 1 * (56096539199968938357 : Int) = (4513960693750000000 : Int) * 56096539199968938357 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G018082P00AtanReduced - ((q11EdgeS002G018082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G018082P00AtanReduced * ((q11EdgeS002G018082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4513960693750000000) (56096539199968938357) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G018082P00AtanRatio = N3.frac (4513960693750000000) (56096539199968938357) := rfl
  have hInt35 : (56096539199968938357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (56096539199968938357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (4513960693750000000 : Int) * 56096539199968938357 = (4513960693750000000 : Int) * 56096539199968938357 := rfl
  have hBridge38 : ((q11EdgeS002G018082P00AtanReduced - ((q11EdgeS002G018082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G018082P00AtanReduced * ((q11EdgeS002G018082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G018082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G018082P00AtanDown_exact : rdn q11EdgeS002G018082P00AtanRatio = q11EdgeS002G018082P00AtanDown := by
  have hBridge1 : q11EdgeS002G018082P00AtanRatio = N3.frac (4513960693750000000) (56096539199968938357) := rfl
  have hInt2 : 0 < (56096539199968938357 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (88475195455 : Int) * 56096539199968938357 ≤ (4513960693750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35623578535578432565 rfl
  have hInt4 : (4513960693750000000 : Int) * 1099511627776 < ((88475195455 : Int)+1) * 56096539199968938357 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20472960664390505791 rfl
  have hBridge5 : (rdn q11EdgeS002G018082P00AtanRatio) = N3.frac (88475195455) 1099511627776 := root129_rdn_cert (88475195455 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G018082P00AtanDown = N3.frac (88475195455) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (88475195455 : Int) * 1099511627776 = (88475195455 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G018082P00AtanRatio) = q11EdgeS002G018082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G018082P00AtanUp_exact : rup q11EdgeS002G018082P00AtanRatio = q11EdgeS002G018082P00AtanUp := by
  have hBridge1 : q11EdgeS002G018082P00AtanRatio = N3.frac (4513960693750000000) (56096539199968938357) := rfl
  have hInt2 : 0 < (56096539199968938357 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((88475195456 : Int)-1) * 56096539199968938357 < (4513960693750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35623578535578432564 rfl
  have hInt4 : (4513960693750000000 : Int) * 1099511627776 ≤ (88475195456 : Int) * 56096539199968938357 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20472960664390505792 rfl
  have hBridge5 : (rup q11EdgeS002G018082P00AtanRatio) = N3.frac (88475195456) 1099511627776 := root129_rup_cert (88475195456 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G018082P00AtanUp = N3.frac (1382424929) (17179869184) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (88475195456 : Int) * 17179869184 = (1382424929 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G018082P00AtanRatio) = q11EdgeS002G018082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G018082P00AtanH0 : Rat := ((1785651733854970176936541443358429453880679669676684197108953255881932134229662955696182590301653843302089349283831954537793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS002G018082P00AtanH1 : Rat := ((491504901166860424929678118210224608917367014176374688674864345744993252265164566638996283796259391 : Rat) / (693 * 2 ^ 320))
def q11EdgeS002G018082P00AtanH2 : Rat := ((1218790371497121628675344183221799396021966606965402430033947688793545389893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G018082P00AtanH3 : Rat := ((143963848166944475927914223327256120848299527291199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G018082P00AtanH4 : Rat := ((13227733273863716847854711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G018082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G018082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G018082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G018082P00AtanP1 : Rat := ((7827860210800452657025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G018082P00AtanP2 : Rat := ((61275395479832907108470273406638382281850625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G018082P00AtanP3 : Rat := ((479655230177645924125110532465650782754439403971986265215406890625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G018082P00AtanP4 : Rat := ((3754674091209927064379266441665387228312773104809989309169924422741738310817274812890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G018082P00AtanP5 : Rat := ((29391063923105537676828481443439612874303218394778734463267754267774182630881221854722641442779160501962890625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G018082P00AtanP6 : Rat := ((230069139836770493221142956808732914903159040127801935768778853596856820649192861612352244386819219197817896944114659778730712890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G018082P00AtanH6_exact : hsum (-q11EdgeS002G018082P00AtanDown ^ 2) 6 0 = q11EdgeS002G018082P00AtanH6 := by
  have hBridge1 : q11EdgeS002G018082P00AtanDown = N3.frac (88475195455) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (88475195455 : Int) * (88475195455 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7827860210800452657025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G018082P00AtanDown * q11EdgeS002G018082P00AtanDown) = N3.frac (7827860210800452657025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P00AtanDown ^ 2) = (q11EdgeS002G018082P00AtanDown * q11EdgeS002G018082P00AtanDown) := pow_two q11EdgeS002G018082P00AtanDown
  have hBridge8 : (q11EdgeS002G018082P00AtanDown ^ 2) = N3.frac (7827860210800452657025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082P00AtanDown ^ 2)) = N3.frac (-7827860210800452657025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7827860210800452657025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G018082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G018082P00AtanH5_exact : hsum (-q11EdgeS002G018082P00AtanDown ^ 2) 5 1 = q11EdgeS002G018082P00AtanH5 := by
  have hBridge1 : q11EdgeS002G018082P00AtanDown = N3.frac (88475195455) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (88475195455 : Int) * (88475195455 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7827860210800452657025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G018082P00AtanDown * q11EdgeS002G018082P00AtanDown) = N3.frac (7827860210800452657025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P00AtanDown ^ 2) = (q11EdgeS002G018082P00AtanDown * q11EdgeS002G018082P00AtanDown) := pow_two q11EdgeS002G018082P00AtanDown
  have hBridge8 : (q11EdgeS002G018082P00AtanDown ^ 2) = N3.frac (7827860210800452657025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082P00AtanDown ^ 2)) = N3.frac (-7827860210800452657025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7827860210800452657025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7827860210800452657025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G018082P00AtanDown ^ 2)) * q11EdgeS002G018082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G018082P00AtanDown ^ 2)) * q11EdgeS002G018082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G018082P00AtanDown ^ 2)) * q11EdgeS002G018082P00AtanH6)) = q11EdgeS002G018082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082P00AtanDown ^ 2) 5 0 q11EdgeS002G018082P00AtanH6 q11EdgeS002G018082P00AtanH5 q11EdgeS002G018082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_95611196406c15aa : q11EdgeS002G018082P00AtanH4 = N3.frac (13227733273863716847854711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G018082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P00AtanH4_exact : hsum (-q11EdgeS002G018082P00AtanDown ^ 2) 4 2 = q11EdgeS002G018082P00AtanH4 := by
  have hBridge1 : q11EdgeS002G018082P00AtanDown = N3.frac (88475195455) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (88475195455 : Int) * (88475195455 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7827860210800452657025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G018082P00AtanDown * q11EdgeS002G018082P00AtanDown) = N3.frac (7827860210800452657025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P00AtanDown ^ 2) = (q11EdgeS002G018082P00AtanDown * q11EdgeS002G018082P00AtanDown) := pow_two q11EdgeS002G018082P00AtanDown
  have hBridge8 : (q11EdgeS002G018082P00AtanDown ^ 2) = N3.frac (7827860210800452657025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082P00AtanDown ^ 2)) = N3.frac (-7827860210800452657025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7827860210800452657025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082P00AtanH4 = N3.frac (13227733273863716847854711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_95611196406c15aa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7827860210800452657025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7827860210800452657025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G018082P00AtanDown ^ 2)) * q11EdgeS002G018082P00AtanH5) = N3.frac (-7827860210800452657025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7827860210800452657025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13227733273863716847854711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G018082P00AtanDown ^ 2)) * q11EdgeS002G018082P00AtanH5)) = N3.frac (13227733273863716847854711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13227733273863716847854711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13227733273863716847854711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G018082P00AtanDown ^ 2)) * q11EdgeS002G018082P00AtanH5)) = q11EdgeS002G018082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082P00AtanDown ^ 2) 4 1 q11EdgeS002G018082P00AtanH5 q11EdgeS002G018082P00AtanH4 q11EdgeS002G018082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b0d1cbe9335501e0 : q11EdgeS002G018082P00AtanH3 = N3.frac (143963848166944475927914223327256120848299527291199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G018082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P00AtanH3_exact : hsum (-q11EdgeS002G018082P00AtanDown ^ 2) 3 3 = q11EdgeS002G018082P00AtanH3 := by
  have hBridge1 : q11EdgeS002G018082P00AtanDown = N3.frac (88475195455) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (88475195455 : Int) * (88475195455 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7827860210800452657025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G018082P00AtanDown * q11EdgeS002G018082P00AtanDown) = N3.frac (7827860210800452657025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P00AtanDown ^ 2) = (q11EdgeS002G018082P00AtanDown * q11EdgeS002G018082P00AtanDown) := pow_two q11EdgeS002G018082P00AtanDown
  have hBridge8 : (q11EdgeS002G018082P00AtanDown ^ 2) = N3.frac (7827860210800452657025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082P00AtanDown ^ 2)) = N3.frac (-7827860210800452657025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7827860210800452657025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082P00AtanH3 = N3.frac (143963848166944475927914223327256120848299527291199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b0d1cbe9335501e0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082P00AtanH4 = N3.frac (13227733273863716847854711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_95611196406c15aa
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-7827860210800452657025 : Int) * (13227733273863716847854711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-103544846973558996321510730236556871091113494775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082P00AtanDown ^ 2)) * q11EdgeS002G018082P00AtanH4) = N3.frac (-103544846973558996321510730236556871091113494775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-103544846973558996321510730236556871091113494775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143963848166944475927914223327256120848299527291199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G018082P00AtanDown ^ 2)) * q11EdgeS002G018082P00AtanH4)) = N3.frac (143963848166944475927914223327256120848299527291199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143963848166944475927914223327256120848299527291199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143963848166944475927914223327256120848299527291199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G018082P00AtanDown ^ 2)) * q11EdgeS002G018082P00AtanH4)) = q11EdgeS002G018082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082P00AtanDown ^ 2) 3 2 q11EdgeS002G018082P00AtanH4 q11EdgeS002G018082P00AtanH3 q11EdgeS002G018082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5df7b7d211a46509 : q11EdgeS002G018082P00AtanH2 = N3.frac (1218790371497121628675344183221799396021966606965402430033947688793545389893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G018082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P00AtanH2_exact : hsum (-q11EdgeS002G018082P00AtanDown ^ 2) 2 4 = q11EdgeS002G018082P00AtanH2 := by
  have hBridge1 : q11EdgeS002G018082P00AtanDown = N3.frac (88475195455) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (88475195455 : Int) * (88475195455 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7827860210800452657025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G018082P00AtanDown * q11EdgeS002G018082P00AtanDown) = N3.frac (7827860210800452657025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P00AtanDown ^ 2) = (q11EdgeS002G018082P00AtanDown * q11EdgeS002G018082P00AtanDown) := pow_two q11EdgeS002G018082P00AtanDown
  have hBridge8 : (q11EdgeS002G018082P00AtanDown ^ 2) = N3.frac (7827860210800452657025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082P00AtanDown ^ 2)) = N3.frac (-7827860210800452657025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7827860210800452657025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082P00AtanH2 = N3.frac (1218790371497121628675344183221799396021966606965402430033947688793545389893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5df7b7d211a46509
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082P00AtanH3 = N3.frac (143963848166944475927914223327256120848299527291199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b0d1cbe9335501e0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7827860210800452657025 : Int) * (143963848166944475927914223327256120848299527291199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1126928878859742345176196958608627089295946713880301588865081740448022975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082P00AtanDown ^ 2)) * q11EdgeS002G018082P00AtanH3) = N3.frac (-1126928878859742345176196958608627089295946713880301588865081740448022975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1126928878859742345176196958608627089295946713880301588865081740448022975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1218790371497121628675344183221799396021966606965402430033947688793545389893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G018082P00AtanDown ^ 2)) * q11EdgeS002G018082P00AtanH3)) = N3.frac (1218790371497121628675344183221799396021966606965402430033947688793545389893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1218790371497121628675344183221799396021966606965402430033947688793545389893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1218790371497121628675344183221799396021966606965402430033947688793545389893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G018082P00AtanDown ^ 2)) * q11EdgeS002G018082P00AtanH3)) = q11EdgeS002G018082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082P00AtanDown ^ 2) 2 3 q11EdgeS002G018082P00AtanH3 q11EdgeS002G018082P00AtanH2 q11EdgeS002G018082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_825325fa039704e5 : q11EdgeS002G018082P00AtanH1 = N3.frac (491504901166860424929678118210224608917367014176374688674864345744993252265164566638996283796259391) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G018082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P00AtanH1_exact : hsum (-q11EdgeS002G018082P00AtanDown ^ 2) 1 5 = q11EdgeS002G018082P00AtanH1 := by
  have hBridge1 : q11EdgeS002G018082P00AtanDown = N3.frac (88475195455) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (88475195455 : Int) * (88475195455 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7827860210800452657025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G018082P00AtanDown * q11EdgeS002G018082P00AtanDown) = N3.frac (7827860210800452657025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P00AtanDown ^ 2) = (q11EdgeS002G018082P00AtanDown * q11EdgeS002G018082P00AtanDown) := pow_two q11EdgeS002G018082P00AtanDown
  have hBridge8 : (q11EdgeS002G018082P00AtanDown ^ 2) = N3.frac (7827860210800452657025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082P00AtanDown ^ 2)) = N3.frac (-7827860210800452657025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7827860210800452657025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082P00AtanH1 = N3.frac (491504901166860424929678118210224608917367014176374688674864345744993252265164566638996283796259391) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_825325fa039704e5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082P00AtanH2 = N3.frac (1218790371497121628675344183221799396021966606965402430033947688793545389893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5df7b7d211a46509
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7827860210800452657025 : Int) * (1218790371497121628675344183221799396021966606965402430033947688793545389893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-1908104130869804103571895914941929555857730488012101182902265661939504390163400416307958286089665 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082P00AtanDown ^ 2)) * q11EdgeS002G018082P00AtanH2) = N3.frac (-1908104130869804103571895914941929555857730488012101182902265661939504390163400416307958286089665) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-1908104130869804103571895914941929555857730488012101182902265661939504390163400416307958286089665 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (491504901166860424929678118210224608917367014176374688674864345744993252265164566638996283796259391 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G018082P00AtanDown ^ 2)) * q11EdgeS002G018082P00AtanH2)) = N3.frac (491504901166860424929678118210224608917367014176374688674864345744993252265164566638996283796259391) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (491504901166860424929678118210224608917367014176374688674864345744993252265164566638996283796259391 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (491504901166860424929678118210224608917367014176374688674864345744993252265164566638996283796259391 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G018082P00AtanDown ^ 2)) * q11EdgeS002G018082P00AtanH2)) = q11EdgeS002G018082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082P00AtanDown ^ 2) 1 4 q11EdgeS002G018082P00AtanH2 q11EdgeS002G018082P00AtanH1 q11EdgeS002G018082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3a6e34d7b734f70c : q11EdgeS002G018082P00AtanH0 = N3.frac (1785651733854970176936541443358429453880679669676684197108953255881932134229662955696182590301653843302089349283831954537793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G018082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P00AtanH0_exact : hsum (-q11EdgeS002G018082P00AtanDown ^ 2) 0 6 = q11EdgeS002G018082P00AtanH0 := by
  have hBridge1 : q11EdgeS002G018082P00AtanDown = N3.frac (88475195455) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (88475195455 : Int) * (88475195455 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7827860210800452657025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G018082P00AtanDown * q11EdgeS002G018082P00AtanDown) = N3.frac (7827860210800452657025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082P00AtanDown ^ 2) = (q11EdgeS002G018082P00AtanDown * q11EdgeS002G018082P00AtanDown) := pow_two q11EdgeS002G018082P00AtanDown
  have hBridge8 : (q11EdgeS002G018082P00AtanDown ^ 2) = N3.frac (7827860210800452657025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082P00AtanDown ^ 2)) = N3.frac (-7827860210800452657025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7827860210800452657025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082P00AtanH0 = N3.frac (1785651733854970176936541443358429453880679669676684197108953255881932134229662955696182590301653843302089349283831954537793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3a6e34d7b734f70c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082P00AtanH1 = N3.frac (491504901166860424929678118210224608917367014176374688674864345744993252265164566638996283796259391) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_825325fa039704e5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7827860210800452657025 : Int) * (491504901166860424929678118210224608917367014176374688674864345744993252265164566638996283796259391 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-3847431659257475695010542839657775029806444753967697282693678200736667828007992182161639521481673882991548893282058371775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082P00AtanDown ^ 2)) * q11EdgeS002G018082P00AtanH1) = N3.frac (-3847431659257475695010542839657775029806444753967697282693678200736667828007992182161639521481673882991548893282058371775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-3847431659257475695010542839657775029806444753967697282693678200736667828007992182161639521481673882991548893282058371775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1785651733854970176936541443358429453880679669676684197108953255881932134229662955696182590301653843302089349283831954537793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G018082P00AtanDown ^ 2)) * q11EdgeS002G018082P00AtanH1)) = N3.frac (1785651733854970176936541443358429453880679669676684197108953255881932134229662955696182590301653843302089349283831954537793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1785651733854970176936541443358429453880679669676684197108953255881932134229662955696182590301653843302089349283831954537793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1785651733854970176936541443358429453880679669676684197108953255881932134229662955696182590301653843302089349283831954537793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G018082P00AtanDown ^ 2)) * q11EdgeS002G018082P00AtanH1)) = q11EdgeS002G018082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082P00AtanDown ^ 2) 0 5 q11EdgeS002G018082P00AtanH1 q11EdgeS002G018082P00AtanH0 q11EdgeS002G018082P00AtanH1_exact hBridge33
theorem q11EdgeS002G018082P00AtanP0_exact : (q11EdgeS002G018082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G018082P00AtanP0 := by
  have hBridge1 : q11EdgeS002G018082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G018082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4d58f03562a0403e : q11EdgeS002G018082P00AtanP1 = N3.frac (7827860210800452657025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G018082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P00AtanP1_exact : (q11EdgeS002G018082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G018082P00AtanP1 := by
  have hBridge1 : q11EdgeS002G018082P00AtanP1 = N3.frac (7827860210800452657025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4d58f03562a0403e
  have hBridge2 : q11EdgeS002G018082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G018082P00AtanDown = N3.frac (88475195455) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (88475195455 : Int) * (88475195455 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7827860210800452657025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G018082P00AtanDown * q11EdgeS002G018082P00AtanDown) = N3.frac (7827860210800452657025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P00AtanDown ^ 2) = (q11EdgeS002G018082P00AtanDown * q11EdgeS002G018082P00AtanDown) := pow_two q11EdgeS002G018082P00AtanDown
  have hBridge10 : (q11EdgeS002G018082P00AtanDown ^ 2) = N3.frac (7827860210800452657025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7827860210800452657025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7827860210800452657025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P00AtanP0 * (q11EdgeS002G018082P00AtanDown ^ 2)) = N3.frac (7827860210800452657025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7827860210800452657025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7827860210800452657025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082P00AtanP0 * (q11EdgeS002G018082P00AtanDown ^ 2)) = q11EdgeS002G018082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P00AtanDown ^ 2) 0 q11EdgeS002G018082P00AtanP0 q11EdgeS002G018082P00AtanP1 q11EdgeS002G018082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5719ce8d928ed335 : q11EdgeS002G018082P00AtanP2 = N3.frac (61275395479832907108470273406638382281850625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G018082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P00AtanP2_exact : (q11EdgeS002G018082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G018082P00AtanP2 := by
  have hBridge1 : q11EdgeS002G018082P00AtanP2 = N3.frac (61275395479832907108470273406638382281850625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5719ce8d928ed335
  have hBridge2 : q11EdgeS002G018082P00AtanP1 = N3.frac (7827860210800452657025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4d58f03562a0403e
  have hBridge3 : q11EdgeS002G018082P00AtanDown = N3.frac (88475195455) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (88475195455 : Int) * (88475195455 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7827860210800452657025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G018082P00AtanDown * q11EdgeS002G018082P00AtanDown) = N3.frac (7827860210800452657025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P00AtanDown ^ 2) = (q11EdgeS002G018082P00AtanDown * q11EdgeS002G018082P00AtanDown) := pow_two q11EdgeS002G018082P00AtanDown
  have hBridge10 : (q11EdgeS002G018082P00AtanDown ^ 2) = N3.frac (7827860210800452657025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7827860210800452657025 : Int) * (7827860210800452657025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (61275395479832907108470273406638382281850625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P00AtanP1 * (q11EdgeS002G018082P00AtanDown ^ 2)) = N3.frac (61275395479832907108470273406638382281850625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (61275395479832907108470273406638382281850625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (61275395479832907108470273406638382281850625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082P00AtanP1 * (q11EdgeS002G018082P00AtanDown ^ 2)) = q11EdgeS002G018082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P00AtanDown ^ 2) 1 q11EdgeS002G018082P00AtanP1 q11EdgeS002G018082P00AtanP2 q11EdgeS002G018082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_98e13f4139aea1d6 : q11EdgeS002G018082P00AtanP3 = N3.frac (479655230177645924125110532465650782754439403971986265215406890625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G018082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P00AtanP3_exact : (q11EdgeS002G018082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G018082P00AtanP3 := by
  have hBridge1 : q11EdgeS002G018082P00AtanP3 = N3.frac (479655230177645924125110532465650782754439403971986265215406890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_98e13f4139aea1d6
  have hBridge2 : q11EdgeS002G018082P00AtanP2 = N3.frac (61275395479832907108470273406638382281850625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5719ce8d928ed335
  have hBridge3 : q11EdgeS002G018082P00AtanDown = N3.frac (88475195455) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (88475195455 : Int) * (88475195455 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7827860210800452657025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G018082P00AtanDown * q11EdgeS002G018082P00AtanDown) = N3.frac (7827860210800452657025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P00AtanDown ^ 2) = (q11EdgeS002G018082P00AtanDown * q11EdgeS002G018082P00AtanDown) := pow_two q11EdgeS002G018082P00AtanDown
  have hBridge10 : (q11EdgeS002G018082P00AtanDown ^ 2) = N3.frac (7827860210800452657025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (61275395479832907108470273406638382281850625 : Int) * (7827860210800452657025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (479655230177645924125110532465650782754439403971986265215406890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P00AtanP2 * (q11EdgeS002G018082P00AtanDown ^ 2)) = N3.frac (479655230177645924125110532465650782754439403971986265215406890625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (479655230177645924125110532465650782754439403971986265215406890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (479655230177645924125110532465650782754439403971986265215406890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082P00AtanP2 * (q11EdgeS002G018082P00AtanDown ^ 2)) = q11EdgeS002G018082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P00AtanDown ^ 2) 2 q11EdgeS002G018082P00AtanP2 q11EdgeS002G018082P00AtanP3 q11EdgeS002G018082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9fe2e23c383482c3 : q11EdgeS002G018082P00AtanP4 = N3.frac (3754674091209927064379266441665387228312773104809989309169924422741738310817274812890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G018082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P00AtanP4_exact : (q11EdgeS002G018082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G018082P00AtanP4 := by
  have hBridge1 : q11EdgeS002G018082P00AtanP4 = N3.frac (3754674091209927064379266441665387228312773104809989309169924422741738310817274812890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9fe2e23c383482c3
  have hBridge2 : q11EdgeS002G018082P00AtanP3 = N3.frac (479655230177645924125110532465650782754439403971986265215406890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_98e13f4139aea1d6
  have hBridge3 : q11EdgeS002G018082P00AtanDown = N3.frac (88475195455) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (88475195455 : Int) * (88475195455 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7827860210800452657025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G018082P00AtanDown * q11EdgeS002G018082P00AtanDown) = N3.frac (7827860210800452657025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P00AtanDown ^ 2) = (q11EdgeS002G018082P00AtanDown * q11EdgeS002G018082P00AtanDown) := pow_two q11EdgeS002G018082P00AtanDown
  have hBridge10 : (q11EdgeS002G018082P00AtanDown ^ 2) = N3.frac (7827860210800452657025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (479655230177645924125110532465650782754439403971986265215406890625 : Int) * (7827860210800452657025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3754674091209927064379266441665387228312773104809989309169924422741738310817274812890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P00AtanP3 * (q11EdgeS002G018082P00AtanDown ^ 2)) = N3.frac (3754674091209927064379266441665387228312773104809989309169924422741738310817274812890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3754674091209927064379266441665387228312773104809989309169924422741738310817274812890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3754674091209927064379266441665387228312773104809989309169924422741738310817274812890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082P00AtanP3 * (q11EdgeS002G018082P00AtanDown ^ 2)) = q11EdgeS002G018082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P00AtanDown ^ 2) 3 q11EdgeS002G018082P00AtanP3 q11EdgeS002G018082P00AtanP4 q11EdgeS002G018082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c4548c21bc9afaa3 : q11EdgeS002G018082P00AtanP5 = N3.frac (29391063923105537676828481443439612874303218394778734463267754267774182630881221854722641442779160501962890625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G018082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P00AtanP5_exact : (q11EdgeS002G018082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G018082P00AtanP5 := by
  have hBridge1 : q11EdgeS002G018082P00AtanP5 = N3.frac (29391063923105537676828481443439612874303218394778734463267754267774182630881221854722641442779160501962890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c4548c21bc9afaa3
  have hBridge2 : q11EdgeS002G018082P00AtanP4 = N3.frac (3754674091209927064379266441665387228312773104809989309169924422741738310817274812890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9fe2e23c383482c3
  have hBridge3 : q11EdgeS002G018082P00AtanDown = N3.frac (88475195455) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (88475195455 : Int) * (88475195455 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7827860210800452657025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G018082P00AtanDown * q11EdgeS002G018082P00AtanDown) = N3.frac (7827860210800452657025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P00AtanDown ^ 2) = (q11EdgeS002G018082P00AtanDown * q11EdgeS002G018082P00AtanDown) := pow_two q11EdgeS002G018082P00AtanDown
  have hBridge10 : (q11EdgeS002G018082P00AtanDown ^ 2) = N3.frac (7827860210800452657025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3754674091209927064379266441665387228312773104809989309169924422741738310817274812890625 : Int) * (7827860210800452657025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (29391063923105537676828481443439612874303218394778734463267754267774182630881221854722641442779160501962890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P00AtanP4 * (q11EdgeS002G018082P00AtanDown ^ 2)) = N3.frac (29391063923105537676828481443439612874303218394778734463267754267774182630881221854722641442779160501962890625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29391063923105537676828481443439612874303218394778734463267754267774182630881221854722641442779160501962890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (29391063923105537676828481443439612874303218394778734463267754267774182630881221854722641442779160501962890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082P00AtanP4 * (q11EdgeS002G018082P00AtanDown ^ 2)) = q11EdgeS002G018082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P00AtanDown ^ 2) 4 q11EdgeS002G018082P00AtanP4 q11EdgeS002G018082P00AtanP5 q11EdgeS002G018082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_52214abae224b7ae : q11EdgeS002G018082P00AtanP6 = N3.frac (230069139836770493221142956808732914903159040127801935768778853596856820649192861612352244386819219197817896944114659778730712890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G018082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P00AtanP6_exact : (q11EdgeS002G018082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G018082P00AtanP6 := by
  have hBridge1 : q11EdgeS002G018082P00AtanP6 = N3.frac (230069139836770493221142956808732914903159040127801935768778853596856820649192861612352244386819219197817896944114659778730712890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_52214abae224b7ae
  have hBridge2 : q11EdgeS002G018082P00AtanP5 = N3.frac (29391063923105537676828481443439612874303218394778734463267754267774182630881221854722641442779160501962890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c4548c21bc9afaa3
  have hBridge3 : q11EdgeS002G018082P00AtanDown = N3.frac (88475195455) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (88475195455 : Int) * (88475195455 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7827860210800452657025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G018082P00AtanDown * q11EdgeS002G018082P00AtanDown) = N3.frac (7827860210800452657025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082P00AtanDown ^ 2) = (q11EdgeS002G018082P00AtanDown * q11EdgeS002G018082P00AtanDown) := pow_two q11EdgeS002G018082P00AtanDown
  have hBridge10 : (q11EdgeS002G018082P00AtanDown ^ 2) = N3.frac (7827860210800452657025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29391063923105537676828481443439612874303218394778734463267754267774182630881221854722641442779160501962890625 : Int) * (7827860210800452657025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (230069139836770493221142956808732914903159040127801935768778853596856820649192861612352244386819219197817896944114659778730712890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082P00AtanP5 * (q11EdgeS002G018082P00AtanDown ^ 2)) = N3.frac (230069139836770493221142956808732914903159040127801935768778853596856820649192861612352244386819219197817896944114659778730712890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (230069139836770493221142956808732914903159040127801935768778853596856820649192861612352244386819219197817896944114659778730712890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (230069139836770493221142956808732914903159040127801935768778853596856820649192861612352244386819219197817896944114659778730712890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082P00AtanP5 * (q11EdgeS002G018082P00AtanDown ^ 2)) = q11EdgeS002G018082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082P00AtanDown ^ 2) 5 q11EdgeS002G018082P00AtanP5 q11EdgeS002G018082P00AtanP6 q11EdgeS002G018082P00AtanP5_exact hBridge19
def q11EdgeS002G018082P00AtanSeries : QI := ⟨((2482911819991720299387780181589185646148925659708408529133816397324047858707105068669773710618321144974801474737133935764592220040195163176774072213560807177845 : Rat) / (9009 * 2 ^ 520)), ((2482911820019872344678768653288413087874772313841925620946647671267861088466125535358256072974713915730232976320576185100528868148006147670917266391273358967179 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS002G018082P00AtanShifted : QI := ⟨((2482911819991720299387780181589185646148925659708408529133816397324047858707105068669773710618321144974801474737133935764592220040195163176774072213560807177845 : Rat) / (9009 * 2 ^ 520)), ((2482911820019872344678768653288413087874772313841925620946647671267861088466125535358256072974713915730232976320576185100528868148006147670917266391273358967179 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS002G018082P00AtanPositive : QI := ⟨((4395485672426654406834402318055797864615602643085579111459811287944628841559088697892492972131347679444766454951712935213858809615307038848522302934763233983346813810931155557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4395485672429339195103979428060177051153490837635218600686036390416103567839502065158956133476301834335719695450278595647667403773586993007237004983297262027055872434453593499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G018082P00AtanValue : QI := ⟨((819411926405 : Rat) / 549755813888), ((409705963203 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_8ddf2e96c8aa4d9b : q11EdgeS002G018082P00AtanSeries.lo = N3.frac (2482911819991720299387780181589185646148925659708408529133816397324047858707105068669773710618321144974801474737133935764592220040195163176774072213560807177845) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G018082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e61c3a43750abdc0 : q11EdgeS002G018082P00AtanSeries.hi = N3.frac (2482911820019872344678768653288413087874772313841925620946647671267861088466125535358256072974713915730232976320576185100528868148006147670917266391273358967179) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G018082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P00AtanSeries_exact : atser q11EdgeS002G018082P00AtanRatio = q11EdgeS002G018082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G018082P00AtanRatio q11EdgeS002G018082P00AtanDown q11EdgeS002G018082P00AtanUp q11EdgeS002G018082P00AtanH0 q11EdgeS002G018082P00AtanP6 q11EdgeS002G018082P00AtanSeries
    q11EdgeS002G018082P00AtanDown_exact q11EdgeS002G018082P00AtanUp_exact q11EdgeS002G018082P00AtanH0_exact q11EdgeS002G018082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082P00AtanDown = N3.frac (88475195455) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G018082P00AtanUp = N3.frac (1382424929) (17179869184) := rfl
  have hBridge6 : q11EdgeS002G018082P00AtanH0 = N3.frac (1785651733854970176936541443358429453880679669676684197108953255881932134229662955696182590301653843302089349283831954537793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3a6e34d7b734f70c
  have hBridge7 : q11EdgeS002G018082P00AtanP6 = N3.frac (230069139836770493221142956808732914903159040127801935768778853596856820649192861612352244386819219197817896944114659778730712890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_52214abae224b7ae
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (88475195455 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88475195455 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G018082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (88475195455 : Int) * (1785651733854970176936541443358429453880679669676684197108953255881932134229662955696182590301653843302089349283831954537793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (157985886167378127027656437332844857553922042022889470995524385244612573979014725863992760274307011195904297787760796449105909859330815 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G018082P00AtanDown * q11EdgeS002G018082P00AtanH0) = N3.frac (157985886167378127027656437332844857553922042022889470995524385244612573979014725863992760274307011195904297787760796449105909859330815) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (88475195455 : Int) * (230069139836770493221142956808732914903159040127801935768778853596856820649192861612352244386819219197817896944114659778730712890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (20355412115221996183717375642149267696948878472257464446670064758652736980587218419143631264431757044277426741627591735854026874809534912109375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G018082P00AtanDown * q11EdgeS002G018082P00AtanP6) = N3.frac (20355412115221996183717375642149267696948878472257464446670064758652736980587218419143631264431757044277426741627591735854026874809534912109375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (20355412115221996183717375642149267696948878472257464446670064758652736980587218419143631264431757044277426741627591735854026874809534912109375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (20355412115221996183717375642149267696948878472257464446670064758652736980587218419143631264431757044277426741627591735854026874809534912109375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G018082P00AtanDown * q11EdgeS002G018082P00AtanP6) / (13 : Rat)) = N3.frac (20355412115221996183717375642149267696948878472257464446670064758652736980587218419143631264431757044277426741627591735854026874809534912109375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((157985886167378127027656437332844857553922042022889470995524385244612573979014725863992760274307011195904297787760796449105909859330815 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (20355412115221996183717375642149267696948878472257464446670064758652736980587218419143631264431757044277426741627591735854026874809534912109375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2482911819991720299387780181589185646148925659708408529133816397324047858707105068669773710618321144974801474737133935764592220040195163176774072213560807177845 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G018082P00AtanDown * q11EdgeS002G018082P00AtanH0) - ((q11EdgeS002G018082P00AtanDown * q11EdgeS002G018082P00AtanP6) / (13 : Rat))) = N3.frac (2482911819991720299387780181589185646148925659708408529133816397324047858707105068669773710618321144974801474737133935764592220040195163176774072213560807177845) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((157985886167378127027656437332844857553922042022889470995524385244612573979014725863992760274307011195904297787760796449105909859330815 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (20355412115221996183717375642149267696948878472257464446670064758652736980587218419143631264431757044277426741627591735854026874809534912109375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2482911819991748511988971879275896278431565678593436500279378946169770943416860561363228804503050078047733977152397304278056115882341056858022558228948990771595 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G018082P00AtanDown * q11EdgeS002G018082P00AtanH0) + ((q11EdgeS002G018082P00AtanDown * q11EdgeS002G018082P00AtanP6) / (13 : Rat))) = N3.frac (2482911819991748511988971879275896278431565678593436500279378946169770943416860561363228804503050078047733977152397304278056115882341056858022558228948990771595) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1382424929 : Int) * 1099511627776 - (88475195455 : Int) * 17179869184) * (1099511627776 : Int) = (1 : Int) * 17179869184 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G018082P00AtanUp - q11EdgeS002G018082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((2482911819991748511988971879275896278431565678593436500279378946169770943416860561363228804503050078047733977152397304278056115882341056858022558228948990771595 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2482911820019872344678768653288413087874772313841925620946647671267861088466125535358256072974713915730232976320576185100528868148006147670917266391273358967179 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G018082P00AtanDown * q11EdgeS002G018082P00AtanH0) + ((q11EdgeS002G018082P00AtanDown * q11EdgeS002G018082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G018082P00AtanUp - q11EdgeS002G018082P00AtanDown)) = N3.frac (2482911820019872344678768653288413087874772313841925620946647671267861088466125535358256072974713915730232976320576185100528868148006147670917266391273358967179) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G018082P00AtanSeries.lo = N3.frac (2482911819991720299387780181589185646148925659708408529133816397324047858707105068669773710618321144974801474737133935764592220040195163176774072213560807177845) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ddf2e96c8aa4d9b
  have hBridge52 : q11EdgeS002G018082P00AtanSeries.hi = N3.frac (2482911820019872344678768653288413087874772313841925620946647671267861088466125535358256072974713915730232976320576185100528868148006147670917266391273358967179) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e61c3a43750abdc0
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (2482911819991720299387780181589185646148925659708408529133816397324047858707105068669773710618321144974801474737133935764592220040195163176774072213560807177845 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2482911819991720299387780181589185646148925659708408529133816397324047858707105068669773710618321144974801474737133935764592220040195163176774072213560807177845 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G018082P00AtanDown * q11EdgeS002G018082P00AtanH0) - ((q11EdgeS002G018082P00AtanDown * q11EdgeS002G018082P00AtanP6) / (13 : Rat))) = q11EdgeS002G018082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (2482911820019872344678768653288413087874772313841925620946647671267861088466125535358256072974713915730232976320576185100528868148006147670917266391273358967179 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2482911820019872344678768653288413087874772313841925620946647671267861088466125535358256072974713915730232976320576185100528868148006147670917266391273358967179 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G018082P00AtanDown * q11EdgeS002G018082P00AtanH0) + ((q11EdgeS002G018082P00AtanDown * q11EdgeS002G018082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G018082P00AtanUp - q11EdgeS002G018082P00AtanDown)) = q11EdgeS002G018082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8cf1ec294ead0c93 : q11EdgeS002G018082P00AtanShifted.lo = N3.frac (2482911819991720299387780181589185646148925659708408529133816397324047858707105068669773710618321144974801474737133935764592220040195163176774072213560807177845) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G018082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9c1ae88e1c9f3ba0 : q11EdgeS002G018082P00AtanShifted.hi = N3.frac (2482911820019872344678768653288413087874772313841925620946647671267861088466125535358256072974713915730232976320576185100528868148006147670917266391273358967179) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G018082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P00AtanShifted_exact : atanS q11EdgeS002G018082P00AtanReduced = q11EdgeS002G018082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G018082P00AtanReduced q11EdgeS002G018082P00AtanRatio q11EdgeS002G018082P00AtanIndex q11EdgeS002G018082P00AtanSeries q11EdgeS002G018082P00AtanShifted
    q11EdgeS002G018082P00AtanIndex_exact q11EdgeS002G018082P00AtanRatio_exact q11EdgeS002G018082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082P00AtanSeries.lo = N3.frac (2482911819991720299387780181589185646148925659708408529133816397324047858707105068669773710618321144974801474737133935764592220040195163176774072213560807177845) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ddf2e96c8aa4d9b
  have hBridge5 : q11EdgeS002G018082P00AtanSeries.hi = N3.frac (2482911820019872344678768653288413087874772313841925620946647671267861088466125535358256072974713915730232976320576185100528868148006147670917266391273358967179) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e61c3a43750abdc0
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2482911819991720299387780181589185646148925659708408529133816397324047858707105068669773710618321144974801474737133935764592220040195163176774072213560807177845 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2482911819991720299387780181589185646148925659708408529133816397324047858707105068669773710618321144974801474737133935764592220040195163176774072213560807177845 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G018082P00AtanSeries.lo) = N3.frac (2482911819991720299387780181589185646148925659708408529133816397324047858707105068669773710618321144974801474737133935764592220040195163176774072213560807177845) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2482911820019872344678768653288413087874772313841925620946647671267861088466125535358256072974713915730232976320576185100528868148006147670917266391273358967179 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2482911820019872344678768653288413087874772313841925620946647671267861088466125535358256072974713915730232976320576185100528868148006147670917266391273358967179 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G018082P00AtanSeries.hi) = N3.frac (2482911820019872344678768653288413087874772313841925620946647671267861088466125535358256072974713915730232976320576185100528868148006147670917266391273358967179) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G018082P00AtanShifted.lo = N3.frac (2482911819991720299387780181589185646148925659708408529133816397324047858707105068669773710618321144974801474737133935764592220040195163176774072213560807177845) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8cf1ec294ead0c93
  have hBridge17 : q11EdgeS002G018082P00AtanShifted.hi = N3.frac (2482911820019872344678768653288413087874772313841925620946647671267861088466125535358256072974713915730232976320576185100528868148006147670917266391273358967179) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c1ae88e1c9f3ba0
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (2482911819991720299387780181589185646148925659708408529133816397324047858707105068669773710618321144974801474737133935764592220040195163176774072213560807177845 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2482911819991720299387780181589185646148925659708408529133816397324047858707105068669773710618321144974801474737133935764592220040195163176774072213560807177845 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G018082P00AtanSeries.lo) = q11EdgeS002G018082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (2482911820019872344678768653288413087874772313841925620946647671267861088466125535358256072974713915730232976320576185100528868148006147670917266391273358967179 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2482911820019872344678768653288413087874772313841925620946647671267861088466125535358256072974713915730232976320576185100528868148006147670917266391273358967179 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G018082P00AtanSeries.hi) = q11EdgeS002G018082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G018082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e97f9280a47973fd : q11EdgeS002G018082P00AtanPositive.lo = N3.frac (4395485672426654406834402318055797864615602643085579111459811287944628841559088697892492972131347679444766454951712935213858809615307038848522302934763233983346813810931155557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G018082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bb11b0e98fad7065 : q11EdgeS002G018082P00AtanPositive.hi = N3.frac (4395485672429339195103979428060177051153490837635218600686036390416103567839502065158956133476301834335719695450278595647667403773586993007237004983297262027055872434453593499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G018082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082P00AtanPositive_exact : atanP q11EdgeS002G018082P00AtanMagnitude = q11EdgeS002G018082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G018082P00AtanMagnitude q11EdgeS002G018082P00AtanReduced q11EdgeS002G018082P00AtanShifted q11EdgeS002G018082P00AtanPositive
    q11EdgeS002G018082P00AtanReduced_exact q11EdgeS002G018082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082P00AtanMagnitude = N3.frac (56096539199968938357) (4513960693750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4513960693750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4513960693749999999 rfl
  have hInt7 : (1 : Int) * 4513960693750000000 < (56096539199968938357 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51582578506218938356 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G018082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G018082P00AtanShifted.lo = N3.frac (2482911819991720299387780181589185646148925659708408529133816397324047858707105068669773710618321144974801474737133935764592220040195163176774072213560807177845) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8cf1ec294ead0c93
  have hBridge24 : q11EdgeS002G018082P00AtanShifted.hi = N3.frac (2482911820019872344678768653288413087874772313841925620946647671267861088466125535358256072974713915730232976320576185100528868148006147670917266391273358967179) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c1ae88e1c9f3ba0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (2482911820019872344678768653288413087874772313841925620946647671267861088466125535358256072974713915730232976320576185100528868148006147670917266391273358967179 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4395485672426654406834402318055797864615602643085579111459811287944628841559088697892492972131347679444766454951712935213858809615307038848522302934763233983346813810931155557 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G018082P00AtanShifted.hi) = N3.frac (4395485672426654406834402318055797864615602643085579111459811287944628841559088697892492972131347679444766454951712935213858809615307038848522302934763233983346813810931155557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (2482911819991720299387780181589185646148925659708408529133816397324047858707105068669773710618321144974801474737133935764592220040195163176774072213560807177845 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4395485672429339195103979428060177051153490837635218600686036390416103567839502065158956133476301834335719695450278595647667403773586993007237004983297262027055872434453593499 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G018082P00AtanShifted.lo) = N3.frac (4395485672429339195103979428060177051153490837635218600686036390416103567839502065158956133476301834335719695450278595647667403773586993007237004983297262027055872434453593499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G018082P00AtanPositive.lo = N3.frac (4395485672426654406834402318055797864615602643085579111459811287944628841559088697892492972131347679444766454951712935213858809615307038848522302934763233983346813810931155557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e97f9280a47973fd
  have hBridge46 : q11EdgeS002G018082P00AtanPositive.hi = N3.frac (4395485672429339195103979428060177051153490837635218600686036390416103567839502065158956133476301834335719695450278595647667403773586993007237004983297262027055872434453593499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bb11b0e98fad7065
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4395485672426654406834402318055797864615602643085579111459811287944628841559088697892492972131347679444766454951712935213858809615307038848522302934763233983346813810931155557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4395485672426654406834402318055797864615602643085579111459811287944628841559088697892492972131347679444766454951712935213858809615307038848522302934763233983346813810931155557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G018082P00AtanShifted.hi) = q11EdgeS002G018082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4395485672429339195103979428060177051153490837635218600686036390416103567839502065158956133476301834335719695450278595647667403773586993007237004983297262027055872434453593499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4395485672429339195103979428060177051153490837635218600686036390416103567839502065158956133476301834335719695450278595647667403773586993007237004983297262027055872434453593499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G018082P00AtanShifted.lo) = q11EdgeS002G018082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G018082P00AtanValue_exact : atanI q11EdgeS002G018082P00AtanArgument = q11EdgeS002G018082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G018082P00AtanArgument q11EdgeS002G018082P00AtanMagnitude q11EdgeS002G018082P00AtanPositive q11EdgeS002G018082P00AtanValue
    q11EdgeS002G018082P00AtanMagnitude_exact q11EdgeS002G018082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082P00AtanArgument = N3.frac (56096539199968938357) (4513960693750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4513960693750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4513960693749999999 rfl
  have hInt7 : (0 : Int) * 4513960693750000000 ≤ (56096539199968938357 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56096539199968938357 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G018082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G018082P00AtanPositive.lo = N3.frac (4395485672426654406834402318055797864615602643085579111459811287944628841559088697892492972131347679444766454951712935213858809615307038848522302934763233983346813810931155557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e97f9280a47973fd
  have hBridge10 : q11EdgeS002G018082P00AtanPositive.hi = N3.frac (4395485672429339195103979428060177051153490837635218600686036390416103567839502065158956133476301834335719695450278595647667403773586993007237004983297262027055872434453593499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bb11b0e98fad7065
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1638823852810 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4395485672426654406834402318055797864615602643085579111459811287944628841559088697892492972131347679444766454951712935213858809615307038848522302934763233983346813810931155557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2929820948886625606411134748475691626262628811354315512883380806125775179828829929868248214494844752060054585857943630529060010491143990565868182666339825600112748749737951232 rfl
  have hInt13 : (4395485672426654406834402318055797864615602643085579111459811287944628841559088697892492972131347679444766454951712935213858809615307038848522302934763233983346813810931155557 : Int) * 1099511627776 < ((1638823852810 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 19176649767008604283747849396292449969344007925881555962116387392031757352141376626089811681562303117179227872575237443143815931044160035875487838929012799887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G018082P00AtanPositive.lo) = N3.frac (1638823852810) 1099511627776 := root129_rdn_cert (1638823852810 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1638823852812 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4395485672429339195103979428060177051153490837635218600686036390416103567839502065158956133476301834335719695450278595647667403773586993007237004983297262027055872434453593499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2932779270749629915781026029211902236798542025170095570241460512429315511946084688103374476564866933762755868920790428745413169428018545330615441025650910905878453218101428223 rfl
  have hInt17 : (4395485672429339195103979428060177051153490837635218600686036390416103567839502065158956133476301834335719695450278595647667403773586993007237004983297262027055872434453593499 : Int) * 1099511627776 ≤ (1638823852812 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 16218327904004294913856568660081839433430794110101498604036681088491425234886618390963549611540121414477944809728439226790656994169605271128229479617927494121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G018082P00AtanPositive.hi) = N3.frac (1638823852812) 1099511627776 := root129_rup_cert (1638823852812 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G018082P00AtanValue.lo = N3.frac (819411926405) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G018082P00AtanValue.hi = N3.frac (409705963203) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1638823852810 : Int) * 549755813888 = (819411926405 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G018082P00AtanPositive.lo) = q11EdgeS002G018082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1638823852812 : Int) * 274877906944 = (409705963203 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G018082P00AtanPositive.hi) = q11EdgeS002G018082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G018082P00 : EV := ⟨⟨((-271227834497 : Rat) / 1099511627776), ((-135613917247 : Rat) / 549755813888)⟩, ⟨((1682011712145 : Rat) / 2199023255552), ((841005856073 : Rat) / 1099511627776)⟩, ⟨((819411926405 : Rat) / 549755813888), ((409705963203 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G018082P00AtU_exact : edge q11EdgeS002G018082P00U q11EdgeS002G018082Y = q11EdgeS002G018082P00 := by
  refine q11Edge082_exact q11EdgeS002G018082P00U q11EdgeS002G018082Y q11EdgeS002G018082P00LogArgument q11EdgeS002G018082P00AtanArgument q11EdgeS002G018082P00LogValue q11EdgeS002G018082P00AtanValue q11EdgeS002G018082P00
    q11EdgeS002G018082P00LogArgument_exact q11EdgeS002G018082P00AtanArgument_exact q11EdgeS002G018082P00LogValue_exact q11EdgeS002G018082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082P00U = N3.frac (168289617599906815071) (78572607196634645000) := rfl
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
  have hInt18 : (0 : Int) * 78572607196634645000 ≤ (168289617599906815071 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168289617599906815071 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G018082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15714521439326929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15714521439326928 rfl
  have hInt22 : (0 : Int) * 15714521439326929 ≤ (2708376416250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2708376416250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G018082P00LogValue.lo = N3.frac (1682011712145) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G018082P00LogValue.hi = N3.frac (841005856073) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1682011712145 : Int) * (2199023255552 : Int) = (1682011712145 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P00LogValue.lo) = N3.frac (1682011712145) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (841005856073 : Int) * (1099511627776 : Int) = (841005856073 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P00LogValue.hi) = N3.frac (841005856073) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G018082P00AtanValue.lo = N3.frac (819411926405) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G018082P00AtanValue.hi = N3.frac (409705963203) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1682011712145 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-517011543407 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P00LogValue.lo) - (1 : Rat)) = N3.frac (-517011543407) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172782990474752021266211799040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (168289617599906815071 : Int) * (-517011543407 : Int) * (172782990474752021266211799040000 : Int) = (-87007674934701653479235438286897 : Int) * 78572607196634645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G018082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P00LogValue.lo) - (1 : Rat))) = N3.frac (-87007674934701653479235438286897) (172782990474752021266211799040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (539946845233600066456911872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2708376416250000 : Int) * (819411926405 : Int) * (539946845233600066456911872 : Int) = (138704746041830165380078125 : Int) * 15714521439326929 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G018082Y * q11EdgeS002G018082P00AtanValue.lo) = N3.frac (138704746041830165380078125) (539946845233600066456911872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172782990474752021266211799040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (539946845233600066456911872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172782990474752021266211799040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-87007674934701653479235438286897 : Int) * 539946845233600066456911872 + (138704746041830165380078125 : Int) * 172782990474752021266211799040000) * (172782990474752021266211799040000 : Int) = (-42622156201316000557610438286897 : Int) * 172782990474752021266211799040000 * 539946845233600066456911872 := rfl
  have hBridge57 : ((q11EdgeS002G018082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082P00AtanValue.lo)) = N3.frac (-42622156201316000557610438286897) (172782990474752021266211799040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((841005856073 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-258505771703 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P00LogValue.hi) - (1 : Rat)) = N3.frac (-258505771703) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (86391495237376010633105899520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (168289617599906815071 : Int) * (-258505771703 : Int) * (86391495237376010633105899520000 : Int) = (-43503837467266681930817765735913 : Int) * 78572607196634645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G018082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P00LogValue.hi) - (1 : Rat))) = N3.frac (-43503837467266681930817765735913) (86391495237376010633105899520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (269973422616800033228455936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2708376416250000 : Int) * (409705963203 : Int) * (269973422616800033228455936 : Int) = (69352373020999719453046875 : Int) * 15714521439326929 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G018082Y * q11EdgeS002G018082P00AtanValue.hi) = N3.frac (69352373020999719453046875) (269973422616800033228455936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (86391495237376010633105899520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (269973422616800033228455936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (86391495237376010633105899520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-43503837467266681930817765735913 : Int) * 269973422616800033228455936 + (69352373020999719453046875 : Int) * 86391495237376010633105899520000) * (86391495237376010633105899520000 : Int) = (-21311078100546771705842765735913 : Int) * 86391495237376010633105899520000 * 269973422616800033228455936 := rfl
  have hBridge77 : ((q11EdgeS002G018082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082P00AtanValue.hi)) = N3.frac (-21311078100546771705842765735913) (86391495237376010633105899520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172782990474752021266211799040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-271227834497 : Int) * 172782990474752021266211799040000 ≤ (-42622156201316000557610438286897 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 150880154655941542454830120828928 rfl
  have hInt80 : (-42622156201316000557610438286897 : Int) * 1099511627776 < ((-271227834497 : Int)+1) * 172782990474752021266211799040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21902835818810478811381678211071 rfl
  have hBridge81 : (rdn ((q11EdgeS002G018082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082P00AtanValue.lo))) = N3.frac (-271227834497) 1099511627776 := root129_rdn_cert (-271227834497 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (86391495237376010633105899520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-271227834494 : Int)-1) * 86391495237376010633105899520000 < (-21311078100546771705842765735913 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24954196166367478611118770880511 rfl
  have hInt84 : (-21311078100546771705842765735913 : Int) * 1099511627776 ≤ (-271227834494 : Int) * 86391495237376010633105899520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61437299071008532021987128639488 rfl
  have hBridge85 : (rup ((q11EdgeS002G018082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082P00AtanValue.hi))) = N3.frac (-271227834494) 1099511627776 := root129_rup_cert (-271227834494 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G018082P00.g.lo = N3.frac (-271227834497) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-271227834497 : Int) * 1099511627776 = (-271227834497 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G018082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082P00AtanValue.lo))) = q11EdgeS002G018082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G018082P00.g.hi = N3.frac (-135613917247) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-271227834494 : Int) * 549755813888 = (-135613917247 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G018082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082P00AtanValue.hi))) = q11EdgeS002G018082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G018082P00.l.lo = N3.frac (1682011712145) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1682011712145 : Int) * 2199023255552 = (1682011712145 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P00LogValue.lo) = q11EdgeS002G018082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G018082P00.l.hi = N3.frac (841005856073) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (841005856073 : Int) * 1099511627776 = (841005856073 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082P00LogValue.hi) = q11EdgeS002G018082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G018082P00.a.lo = N3.frac (819411926405) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (819411926405 : Int) * 549755813888 = (819411926405 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G018082P00AtanValue.lo = q11EdgeS002G018082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G018082P00.a.hi = N3.frac (409705963203) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (409705963203 : Int) * 274877906944 = (409705963203 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G018082P00AtanValue.hi = q11EdgeS002G018082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G018082P00_exact : edge (q11EdgeS002G018082X - pinnedEdge 0) q11EdgeS002G018082Y = q11EdgeS002G018082P00 := by
  rw [q11EdgeS002G018082P00U_exact]
  exact q11EdgeS002G018082P00AtU_exact

end Li2Lean.P0.Q11Data
end
