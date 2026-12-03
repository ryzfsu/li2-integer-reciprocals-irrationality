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
def q11EdgeS002G018082E0U : Rat := ((187932769399065476321 : Rat) / 78572607196634645000)
def q11EdgeS002G018082E0LogArgument : Rat := ((35502108384304800945473742589306611695041 : Rat) / 6173654601676642407004213614276025000000)
def q11EdgeS002G018082E0AtanArgument : Rat := ((187932769399065476321 : Rat) / 13541882081250000000)
theorem q11EdgeS002G018082E0U_exact : q11EdgeS002G018082X = q11EdgeS002G018082E0U := by
  have hBridge1 : q11EdgeS002G018082X = N3.frac (187932769399065476321) (78572607196634645000) := rfl
  have hBridge2 : q11EdgeS002G018082E0U = N3.frac (187932769399065476321) (78572607196634645000) := rfl
  have hInt3 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187932769399065476321 : Int) * 78572607196634645000 = (187932769399065476321 : Int) * 78572607196634645000 := rfl
  have hBridge6 : q11EdgeS002G018082X = q11EdgeS002G018082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS002G018082E0LogArgument_exact : q11EdgeS002G018082E0U ^ 2 + q11EdgeS002G018082Y ^ 2 = q11EdgeS002G018082E0LogArgument := by
  have hBridge1 : q11EdgeS002G018082E0U = N3.frac (187932769399065476321) (78572607196634645000) := rfl
  have hInt2 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187932769399065476321 : Int) * (187932769399065476321 : Int) * (6173654601676642407004213614276025000000 : Int) = (35318725814002321113872180089306611695041 : Int) * 78572607196634645000 * 78572607196634645000 := rfl
  have hBridge6 : (q11EdgeS002G018082E0U * q11EdgeS002G018082E0U) = N3.frac (35318725814002321113872180089306611695041) (6173654601676642407004213614276025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082E0U ^ 2) = (q11EdgeS002G018082E0U * q11EdgeS002G018082E0U) := pow_two q11EdgeS002G018082E0U
  have hBridge8 : (q11EdgeS002G018082E0U ^ 2) = N3.frac (35318725814002321113872180089306611695041) (6173654601676642407004213614276025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((35318725814002321113872180089306611695041 : Int) * 246946184067065696280168544571041 + (7335302812099193264062500000000 : Int) * 6173654601676642407004213614276025000000) * (6173654601676642407004213614276025000000 : Int) = (35502108384304800945473742589306611695041 : Int) * 6173654601676642407004213614276025000000 * 246946184067065696280168544571041 := rfl
  have hBridge21 : ((q11EdgeS002G018082E0U ^ 2) + (q11EdgeS002G018082Y ^ 2)) = N3.frac (35502108384304800945473742589306611695041) (6173654601676642407004213614276025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G018082E0LogArgument = N3.frac (35502108384304800945473742589306611695041) (6173654601676642407004213614276025000000) := rfl
  have hInt23 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35502108384304800945473742589306611695041 : Int) * 6173654601676642407004213614276025000000 = (35502108384304800945473742589306611695041 : Int) * 6173654601676642407004213614276025000000 := rfl
  have hBridge26 : ((q11EdgeS002G018082E0U ^ 2) + (q11EdgeS002G018082Y ^ 2)) = q11EdgeS002G018082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G018082E0AtanArgument_exact : q11EdgeS002G018082E0U / q11EdgeS002G018082Y = q11EdgeS002G018082E0AtanArgument := by
  have hBridge1 : q11EdgeS002G018082E0U = N3.frac (187932769399065476321) (78572607196634645000) := rfl
  have hBridge2 : q11EdgeS002G018082Y = N3.frac (2708376416250000) (15714521439326929) := rfl
  have hInt3 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13541882081250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2708376416250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (187932769399065476321 : Int) * 15714521439326929 * (13541882081250000000 : Int) = (187932769399065476321 : Int) * 78572607196634645000 * (2708376416250000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G018082E0U / q11EdgeS002G018082Y) = N3.frac (187932769399065476321) (13541882081250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G018082E0AtanArgument = N3.frac (187932769399065476321) (13541882081250000000) := rfl
  have hInt10 : (13541882081250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (13541882081250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (187932769399065476321 : Int) * 13541882081250000000 = (187932769399065476321 : Int) * 13541882081250000000 := rfl
  have hBridge13 : (q11EdgeS002G018082E0U / q11EdgeS002G018082Y) = q11EdgeS002G018082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G018082E0LogK : Int := 3
def q11EdgeS002G018082E0LogDown : Rat := ((790354002159 : Rat) / 1099511627776)
def q11EdgeS002G018082E0LogUp : Rat := ((49397125135 : Rat) / 68719476736)
def q11EdgeS002G018082E0LogY : Rat := ((-309157625617 : Rat) / 1889865629935)
theorem q11EdgeS002G018082E0LogK_exact : logRed q11EdgeS002G018082E0LogArgument = q11EdgeS002G018082E0LogK := by
  have hBridge1 : q11EdgeS002G018082E0LogArgument = N3.frac (35502108384304800945473742589306611695041) (6173654601676642407004213614276025000000) := rfl
  have hInt2 : (6173654601676642407004213614276025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-854803072733261659407380088383360997439 : Int) * 35502108384304800945473742589306611695041 + (4915615351589527892260044769385008832810 : Int) * 6173654601676642407004213614276025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G018082E0LogArgument.num = (35502108384304800945473742589306611695041 : Int) ∧ q11EdgeS002G018082E0LogArgument.den = (6173654601676642407004213614276025000000 : Nat) := N3.canonical hInt2 (-854803072733261659407380088383360997439) (4915615351589527892260044769385008832810) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 35502108384304800945473742589306611695041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (35502108384304800945473742589306611695041 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 35502108384304800945473742589306611695041 = 134 := N3.log2 hInt5 hInt6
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
  have hInt21 : (35502108384304800945473742589306611695041 : Int) * 1 * (24694618406706569628016854457104100000000 : Int) = (35502108384304800945473742589306611695041 : Int) * 6173654601676642407004213614276025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G018082E0LogArgument / pow2z (2 : Int)) = N3.frac (35502108384304800945473742589306611695041) (24694618406706569628016854457104100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (24694618406706569628016854457104100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24694618406706569628016854457104099999999 rfl
  have hInt41 : (4 : Int) * 24694618406706569628016854457104100000000 < (35502108384304800945473742589306611695041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7727851526088124324353809939503435085122 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G018082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G018082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G018082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 35502108384304800945473742589306611695041 : Int) - (Nat.log2 6173654601676642407004213614276025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G018082E0LogArgument (2) he hBridge42
theorem q11EdgeS002G018082E0LogDown_exact : rdn (q11EdgeS002G018082E0LogArgument / pow2z q11EdgeS002G018082E0LogK) = q11EdgeS002G018082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G018082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G018082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G018082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082E0LogArgument = N3.frac (35502108384304800945473742589306611695041) (6173654601676642407004213614276025000000) := rfl
  have hInt10 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49389236813413139256033708914208200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35502108384304800945473742589306611695041 : Int) * 1 * (49389236813413139256033708914208200000000 : Int) = (35502108384304800945473742589306611695041 : Int) * 6173654601676642407004213614276025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082E0LogArgument / pow2z q11EdgeS002G018082E0LogK) = N3.frac (35502108384304800945473742589306611695041) (49389236813413139256033708914208200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49389236813413139256033708914208200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (790354002159 : Int) * 49389236813413139256033708914208200000000 ≤ (35502108384304800945473742589306611695041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47258513967264904878444427398184617058816 rfl
  have hInt18 : (35502108384304800945473742589306611695041 : Int) * 1099511627776 < ((790354002159 : Int)+1) * 49389236813413139256033708914208200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2130722846148234377589281516023582941183 rfl
  have hBridge19 : (rdn (q11EdgeS002G018082E0LogArgument / pow2z q11EdgeS002G018082E0LogK)) = N3.frac (790354002159) 1099511627776 := root129_rdn_cert (790354002159 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G018082E0LogDown = N3.frac (790354002159) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (790354002159 : Int) * 1099511627776 = (790354002159 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G018082E0LogArgument / pow2z q11EdgeS002G018082E0LogK)) = q11EdgeS002G018082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G018082E0LogUp_exact : rup (q11EdgeS002G018082E0LogArgument / pow2z q11EdgeS002G018082E0LogK) = q11EdgeS002G018082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G018082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G018082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G018082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082E0LogArgument = N3.frac (35502108384304800945473742589306611695041) (6173654601676642407004213614276025000000) := rfl
  have hInt10 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49389236813413139256033708914208200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35502108384304800945473742589306611695041 : Int) * 1 * (49389236813413139256033708914208200000000 : Int) = (35502108384304800945473742589306611695041 : Int) * 6173654601676642407004213614276025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082E0LogArgument / pow2z q11EdgeS002G018082E0LogK) = N3.frac (35502108384304800945473742589306611695041) (49389236813413139256033708914208200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49389236813413139256033708914208200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((790354002160 : Int)-1) * 49389236813413139256033708914208200000000 < (35502108384304800945473742589306611695041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47258513967264904878444427398184617058815 rfl
  have hInt18 : (35502108384304800945473742589306611695041 : Int) * 1099511627776 ≤ (790354002160 : Int) * 49389236813413139256033708914208200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2130722846148234377589281516023582941184 rfl
  have hBridge19 : (rup (q11EdgeS002G018082E0LogArgument / pow2z q11EdgeS002G018082E0LogK)) = N3.frac (790354002160) 1099511627776 := root129_rup_cert (790354002160 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G018082E0LogUp = N3.frac (49397125135) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (790354002160 : Int) * 68719476736 = (49397125135 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G018082E0LogArgument / pow2z q11EdgeS002G018082E0LogK)) = q11EdgeS002G018082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G018082E0LogY_exact : logCoordinate q11EdgeS002G018082E0LogDown = q11EdgeS002G018082E0LogY := by
  have hBridge1 : q11EdgeS002G018082E0LogDown = N3.frac (790354002159) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((790354002159 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-309157625617 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G018082E0LogDown - (1 : Rat)) = N3.frac (-309157625617) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((790354002159 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1889865629935 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G018082E0LogDown + (1 : Rat)) = N3.frac (1889865629935) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1889865629935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1889865629935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-309157625617 : Int) * 1099511627776 * (1889865629935 : Int) = (-309157625617 : Int) * 1099511627776 * (1889865629935 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G018082E0LogDown - (1 : Rat)) / (q11EdgeS002G018082E0LogDown + (1 : Rat))) = N3.frac (-309157625617) (1889865629935) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G018082E0LogDown = ((q11EdgeS002G018082E0LogDown - (1 : Rat)) / (q11EdgeS002G018082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G018082E0LogDown = N3.frac (-309157625617) (1889865629935) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G018082E0LogY = N3.frac (-309157625617) (1889865629935) := rfl
  have hInt23 : (1889865629935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1889865629935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-309157625617 : Int) * 1889865629935 = (-309157625617 : Int) * 1889865629935 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G018082E0LogDown = q11EdgeS002G018082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G018082E0LogH0 : Rat := ((406407946785183866795789338013414569168700281014712820891875430560040621623168051793055959785975529549121843686353713562127612 : Rat) / 402756448428483002865553262683089138003858910312544628622995589247576908346358098864610930065566874985609127653405384345703125)
def q11EdgeS002G018082E0LogH1 : Rat := ((38204206441166907983990361920204868004375349862104701264543335179119118692738111981554077467354355783 : Rat) / 112766642225917157963825034520032286234930573764539003659227415637081458498582868038239950836583203125)
def q11EdgeS002G018082E0LogH2 : Rat := ((6437913356155099215932697145989437339496195772995778243490926821062954466272 : Rat) / 31573214155914437369661584645395674720567937015807362704898837345780228703125)
def q11EdgeS002G018082E0LogH3 : Rat := ((1289731535961691584919278611341145872726437859138223 : Rat) / 8840095195333622111171136840304132492541180755483125)
def q11EdgeS002G018082E0LogH4 : Rat := ((40147719028600028260822676 : Rat) / 353587617821751822442318275)
def q11EdgeS002G018082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G018082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G018082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G018082E0LogP1 : Rat := ((95578437477141134630689 : Rat) / 3571592099209614368104225)
def q11EdgeS002G018082E0LogP2 : Rat := ((9135237710571776980479316062847285720420614721 : Rat) / 12756270123136539842959793420352283539020462850625)
def q11EdgeS002G018082E0LogP3 : Rat := ((873131746358706506450067933419737520663109883436961925681390691772769 : Rat) / 45560193587178120302541969185275143896923430037240061623230645520606390625)
def q11EdgeS002G018082E0LogP4 : Rat := ((83452568028652681367896092860068553150652199670262527804353422315406577497627084983521907841 : Rat) / 162722427454425913367712892525299114336119154061383843664108824873133417746872825452005701062890625)
def q11EdgeS002G018082E0LogP5 : Rat := ((7976266055633447498038632091413755923650194452960846895504315652621407155496423616549323300253767539270680228332449 : Rat) / 581178136260437233572226930278627904767473175054176953279935915220168698912493649155282727367340367944601915805779775390625)
def q11EdgeS002G018082E0LogP6 : Rat := ((762359046499404592685286510820386972478414920271389278805870451496921288727413745845092209283546005478409030524568884475222687383929927361 : Rat) / 2075731239701146317500205975388826094240431628191230373202835809518649257387950773150432539392216902136323769519642503761394761712420209590087890625)
theorem q11EdgeS002G018082E0LogH6_exact : hsum (q11EdgeS002G018082E0LogY ^ 2) 6 0 = q11EdgeS002G018082E0LogH6 := by
  have hBridge1 : q11EdgeS002G018082E0LogY = N3.frac (-309157625617) (1889865629935) := rfl
  have hInt2 : (1889865629935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1889865629935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3571592099209614368104225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-309157625617 : Int) * (-309157625617 : Int) * (3571592099209614368104225 : Int) = (95578437477141134630689 : Int) * 1889865629935 * 1889865629935 := rfl
  have hBridge6 : (q11EdgeS002G018082E0LogY * q11EdgeS002G018082E0LogY) = N3.frac (95578437477141134630689) (3571592099209614368104225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082E0LogY ^ 2) = (q11EdgeS002G018082E0LogY * q11EdgeS002G018082E0LogY) := pow_two q11EdgeS002G018082E0LogY
  have hBridge8 : (q11EdgeS002G018082E0LogY ^ 2) = N3.frac (95578437477141134630689) (3571592099209614368104225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G018082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G018082E0LogH5_exact : hsum (q11EdgeS002G018082E0LogY ^ 2) 5 1 = q11EdgeS002G018082E0LogH5 := by
  have hBridge1 : q11EdgeS002G018082E0LogY = N3.frac (-309157625617) (1889865629935) := rfl
  have hInt2 : (1889865629935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1889865629935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3571592099209614368104225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-309157625617 : Int) * (-309157625617 : Int) * (3571592099209614368104225 : Int) = (95578437477141134630689 : Int) * 1889865629935 * 1889865629935 := rfl
  have hBridge6 : (q11EdgeS002G018082E0LogY * q11EdgeS002G018082E0LogY) = N3.frac (95578437477141134630689) (3571592099209614368104225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082E0LogY ^ 2) = (q11EdgeS002G018082E0LogY * q11EdgeS002G018082E0LogY) := pow_two q11EdgeS002G018082E0LogY
  have hBridge8 : (q11EdgeS002G018082E0LogY ^ 2) = N3.frac (95578437477141134630689) (3571592099209614368104225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3571592099209614368104225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95578437477141134630689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3571592099209614368104225 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G018082E0LogY ^ 2) * q11EdgeS002G018082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G018082E0LogY ^ 2) * q11EdgeS002G018082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G018082E0LogY ^ 2) * q11EdgeS002G018082E0LogH6)) = q11EdgeS002G018082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082E0LogY ^ 2) 5 0 q11EdgeS002G018082E0LogH6 q11EdgeS002G018082E0LogH5 q11EdgeS002G018082E0LogH6_exact hBridge32
theorem q11EdgeS002G018082E0LogH4_exact : hsum (q11EdgeS002G018082E0LogY ^ 2) 4 2 = q11EdgeS002G018082E0LogH4 := by
  have hBridge1 : q11EdgeS002G018082E0LogY = N3.frac (-309157625617) (1889865629935) := rfl
  have hInt2 : (1889865629935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1889865629935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3571592099209614368104225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-309157625617 : Int) * (-309157625617 : Int) * (3571592099209614368104225 : Int) = (95578437477141134630689 : Int) * 1889865629935 * 1889865629935 := rfl
  have hBridge6 : (q11EdgeS002G018082E0LogY * q11EdgeS002G018082E0LogY) = N3.frac (95578437477141134630689) (3571592099209614368104225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082E0LogY ^ 2) = (q11EdgeS002G018082E0LogY * q11EdgeS002G018082E0LogY) := pow_two q11EdgeS002G018082E0LogY
  have hBridge8 : (q11EdgeS002G018082E0LogY ^ 2) = N3.frac (95578437477141134630689) (3571592099209614368104225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082E0LogH4 = N3.frac (40147719028600028260822676) (353587617821751822442318275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3571592099209614368104225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39287513091305758049146475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95578437477141134630689 : Int) * (1 : Int) * (39287513091305758049146475 : Int) = (95578437477141134630689 : Int) * 3571592099209614368104225 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G018082E0LogY ^ 2) * q11EdgeS002G018082E0LogH5) = N3.frac (95578437477141134630689) (39287513091305758049146475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39287513091305758049146475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (353587617821751822442318275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39287513091305758049146475 + (95578437477141134630689 : Int) * 9) * (353587617821751822442318275 : Int) = (40147719028600028260822676 : Int) * 9 * 39287513091305758049146475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G018082E0LogY ^ 2) * q11EdgeS002G018082E0LogH5)) = N3.frac (40147719028600028260822676) (353587617821751822442318275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (353587617821751822442318275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (353587617821751822442318275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40147719028600028260822676 : Int) * 353587617821751822442318275 = (40147719028600028260822676 : Int) * 353587617821751822442318275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G018082E0LogY ^ 2) * q11EdgeS002G018082E0LogH5)) = q11EdgeS002G018082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082E0LogY ^ 2) 4 1 q11EdgeS002G018082E0LogH5 q11EdgeS002G018082E0LogH4 q11EdgeS002G018082E0LogH5_exact hBridge32
theorem q11EdgeS002G018082E0LogH3_exact : hsum (q11EdgeS002G018082E0LogY ^ 2) 3 3 = q11EdgeS002G018082E0LogH3 := by
  have hBridge1 : q11EdgeS002G018082E0LogY = N3.frac (-309157625617) (1889865629935) := rfl
  have hInt2 : (1889865629935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1889865629935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3571592099209614368104225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-309157625617 : Int) * (-309157625617 : Int) * (3571592099209614368104225 : Int) = (95578437477141134630689 : Int) * 1889865629935 * 1889865629935 := rfl
  have hBridge6 : (q11EdgeS002G018082E0LogY * q11EdgeS002G018082E0LogY) = N3.frac (95578437477141134630689) (3571592099209614368104225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082E0LogY ^ 2) = (q11EdgeS002G018082E0LogY * q11EdgeS002G018082E0LogY) := pow_two q11EdgeS002G018082E0LogY
  have hBridge8 : (q11EdgeS002G018082E0LogY ^ 2) = N3.frac (95578437477141134630689) (3571592099209614368104225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082E0LogH3 = N3.frac (1289731535961691584919278611341145872726437859138223) (8840095195333622111171136840304132492541180755483125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082E0LogH4 = N3.frac (40147719028600028260822676) (353587617821751822442318275) := rfl
  have hInt19 : (3571592099209614368104225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (353587617821751822442318275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1262870742190517444453019548614876070363025822211875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95578437477141134630689 : Int) * (40147719028600028260822676 : Int) * (1262870742190517444453019548614876070363025822211875 : Int) = (3837256253024877209465580389467114623344576703764 : Int) * 3571592099209614368104225 * 353587617821751822442318275 := rfl
  have hBridge23 : ((q11EdgeS002G018082E0LogY ^ 2) * q11EdgeS002G018082E0LogH4) = N3.frac (3837256253024877209465580389467114623344576703764) (1262870742190517444453019548614876070363025822211875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1262870742190517444453019548614876070363025822211875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8840095195333622111171136840304132492541180755483125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1262870742190517444453019548614876070363025822211875 + (3837256253024877209465580389467114623344576703764 : Int) * 7) * (8840095195333622111171136840304132492541180755483125 : Int) = (1289731535961691584919278611341145872726437859138223 : Int) * 7 * 1262870742190517444453019548614876070363025822211875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G018082E0LogY ^ 2) * q11EdgeS002G018082E0LogH4)) = N3.frac (1289731535961691584919278611341145872726437859138223) (8840095195333622111171136840304132492541180755483125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8840095195333622111171136840304132492541180755483125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8840095195333622111171136840304132492541180755483125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1289731535961691584919278611341145872726437859138223 : Int) * 8840095195333622111171136840304132492541180755483125 = (1289731535961691584919278611341145872726437859138223 : Int) * 8840095195333622111171136840304132492541180755483125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G018082E0LogY ^ 2) * q11EdgeS002G018082E0LogH4)) = q11EdgeS002G018082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082E0LogY ^ 2) 3 2 q11EdgeS002G018082E0LogH4 q11EdgeS002G018082E0LogH3 q11EdgeS002G018082E0LogH4_exact hBridge32
theorem q11EdgeS002G018082E0LogH2_exact : hsum (q11EdgeS002G018082E0LogY ^ 2) 2 4 = q11EdgeS002G018082E0LogH2 := by
  have hBridge1 : q11EdgeS002G018082E0LogY = N3.frac (-309157625617) (1889865629935) := rfl
  have hInt2 : (1889865629935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1889865629935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3571592099209614368104225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-309157625617 : Int) * (-309157625617 : Int) * (3571592099209614368104225 : Int) = (95578437477141134630689 : Int) * 1889865629935 * 1889865629935 := rfl
  have hBridge6 : (q11EdgeS002G018082E0LogY * q11EdgeS002G018082E0LogY) = N3.frac (95578437477141134630689) (3571592099209614368104225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082E0LogY ^ 2) = (q11EdgeS002G018082E0LogY * q11EdgeS002G018082E0LogY) := pow_two q11EdgeS002G018082E0LogY
  have hBridge8 : (q11EdgeS002G018082E0LogY ^ 2) = N3.frac (95578437477141134630689) (3571592099209614368104225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082E0LogH2 = N3.frac (6437913356155099215932697145989437339496195772995778243490926821062954466272) (31573214155914437369661584645395674720567937015807362704898837345780228703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082E0LogH3 = N3.frac (1289731535961691584919278611341145872726437859138223) (8840095195333622111171136840304132492541180755483125) := rfl
  have hInt19 : (3571592099209614368104225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8840095195333622111171136840304132492541180755483125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31573214155914437369661584645395674720567937015807362704898837345780228703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95578437477141134630689 : Int) * (1289731535961691584919278611341145872726437859138223 : Int) * (31573214155914437369661584645395674720567937015807362704898837345780228703125 : Int) = (123270524972211742000380216910302395382608369834305702511159351906908725647 : Int) * 3571592099209614368104225 * 8840095195333622111171136840304132492541180755483125 := rfl
  have hBridge23 : ((q11EdgeS002G018082E0LogY ^ 2) * q11EdgeS002G018082E0LogH3) = N3.frac (123270524972211742000380216910302395382608369834305702511159351906908725647) (31573214155914437369661584645395674720567937015807362704898837345780228703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31573214155914437369661584645395674720567937015807362704898837345780228703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31573214155914437369661584645395674720567937015807362704898837345780228703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 31573214155914437369661584645395674720567937015807362704898837345780228703125 + (123270524972211742000380216910302395382608369834305702511159351906908725647 : Int) * 5) * (31573214155914437369661584645395674720567937015807362704898837345780228703125 : Int) = (6437913356155099215932697145989437339496195772995778243490926821062954466272 : Int) * 5 * 31573214155914437369661584645395674720567937015807362704898837345780228703125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G018082E0LogY ^ 2) * q11EdgeS002G018082E0LogH3)) = N3.frac (6437913356155099215932697145989437339496195772995778243490926821062954466272) (31573214155914437369661584645395674720567937015807362704898837345780228703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31573214155914437369661584645395674720567937015807362704898837345780228703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31573214155914437369661584645395674720567937015807362704898837345780228703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6437913356155099215932697145989437339496195772995778243490926821062954466272 : Int) * 31573214155914437369661584645395674720567937015807362704898837345780228703125 = (6437913356155099215932697145989437339496195772995778243490926821062954466272 : Int) * 31573214155914437369661584645395674720567937015807362704898837345780228703125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G018082E0LogY ^ 2) * q11EdgeS002G018082E0LogH3)) = q11EdgeS002G018082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082E0LogY ^ 2) 2 3 q11EdgeS002G018082E0LogH3 q11EdgeS002G018082E0LogH2 q11EdgeS002G018082E0LogH3_exact hBridge32
theorem q11EdgeS002G018082E0LogH1_exact : hsum (q11EdgeS002G018082E0LogY ^ 2) 1 5 = q11EdgeS002G018082E0LogH1 := by
  have hBridge1 : q11EdgeS002G018082E0LogY = N3.frac (-309157625617) (1889865629935) := rfl
  have hInt2 : (1889865629935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1889865629935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3571592099209614368104225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-309157625617 : Int) * (-309157625617 : Int) * (3571592099209614368104225 : Int) = (95578437477141134630689 : Int) * 1889865629935 * 1889865629935 := rfl
  have hBridge6 : (q11EdgeS002G018082E0LogY * q11EdgeS002G018082E0LogY) = N3.frac (95578437477141134630689) (3571592099209614368104225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082E0LogY ^ 2) = (q11EdgeS002G018082E0LogY * q11EdgeS002G018082E0LogY) := pow_two q11EdgeS002G018082E0LogY
  have hBridge8 : (q11EdgeS002G018082E0LogY ^ 2) = N3.frac (95578437477141134630689) (3571592099209614368104225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082E0LogH1 = N3.frac (38204206441166907983990361920204868004375349862104701264543335179119118692738111981554077467354355783) (112766642225917157963825034520032286234930573764539003659227415637081458498582868038239950836583203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082E0LogH2 = N3.frac (6437913356155099215932697145989437339496195772995778243490926821062954466272) (31573214155914437369661584645395674720567937015807362704898837345780228703125) := rfl
  have hInt19 : (3571592099209614368104225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31573214155914437369661584645395674720567937015807362704898837345780228703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (112766642225917157963825034520032286234930573764539003659227415637081458498582868038239950836583203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95578437477141134630689 : Int) * (6437913356155099215932697145989437339496195772995778243490926821062954466272 : Int) * (112766642225917157963825034520032286234930573764539003659227415637081458498582868038239950836583203125 : Int) = (615325699194521996048683746860772592731825273925033378134196633425299193210489302140760521826621408 : Int) * 3571592099209614368104225 * 31573214155914437369661584645395674720567937015807362704898837345780228703125 := rfl
  have hBridge23 : ((q11EdgeS002G018082E0LogY ^ 2) * q11EdgeS002G018082E0LogH2) = N3.frac (615325699194521996048683746860772592731825273925033378134196633425299193210489302140760521826621408) (112766642225917157963825034520032286234930573764539003659227415637081458498582868038239950836583203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (112766642225917157963825034520032286234930573764539003659227415637081458498582868038239950836583203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (112766642225917157963825034520032286234930573764539003659227415637081458498582868038239950836583203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 112766642225917157963825034520032286234930573764539003659227415637081458498582868038239950836583203125 + (615325699194521996048683746860772592731825273925033378134196633425299193210489302140760521826621408 : Int) * 3) * (112766642225917157963825034520032286234930573764539003659227415637081458498582868038239950836583203125 : Int) = (38204206441166907983990361920204868004375349862104701264543335179119118692738111981554077467354355783 : Int) * 3 * 112766642225917157963825034520032286234930573764539003659227415637081458498582868038239950836583203125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G018082E0LogY ^ 2) * q11EdgeS002G018082E0LogH2)) = N3.frac (38204206441166907983990361920204868004375349862104701264543335179119118692738111981554077467354355783) (112766642225917157963825034520032286234930573764539003659227415637081458498582868038239950836583203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (112766642225917157963825034520032286234930573764539003659227415637081458498582868038239950836583203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (112766642225917157963825034520032286234930573764539003659227415637081458498582868038239950836583203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38204206441166907983990361920204868004375349862104701264543335179119118692738111981554077467354355783 : Int) * 112766642225917157963825034520032286234930573764539003659227415637081458498582868038239950836583203125 = (38204206441166907983990361920204868004375349862104701264543335179119118692738111981554077467354355783 : Int) * 112766642225917157963825034520032286234930573764539003659227415637081458498582868038239950836583203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G018082E0LogY ^ 2) * q11EdgeS002G018082E0LogH2)) = q11EdgeS002G018082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082E0LogY ^ 2) 1 4 q11EdgeS002G018082E0LogH2 q11EdgeS002G018082E0LogH1 q11EdgeS002G018082E0LogH2_exact hBridge32
theorem q11EdgeS002G018082E0LogH0_exact : hsum (q11EdgeS002G018082E0LogY ^ 2) 0 6 = q11EdgeS002G018082E0LogH0 := by
  have hBridge1 : q11EdgeS002G018082E0LogY = N3.frac (-309157625617) (1889865629935) := rfl
  have hInt2 : (1889865629935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1889865629935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3571592099209614368104225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-309157625617 : Int) * (-309157625617 : Int) * (3571592099209614368104225 : Int) = (95578437477141134630689 : Int) * 1889865629935 * 1889865629935 := rfl
  have hBridge6 : (q11EdgeS002G018082E0LogY * q11EdgeS002G018082E0LogY) = N3.frac (95578437477141134630689) (3571592099209614368104225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082E0LogY ^ 2) = (q11EdgeS002G018082E0LogY * q11EdgeS002G018082E0LogY) := pow_two q11EdgeS002G018082E0LogY
  have hBridge8 : (q11EdgeS002G018082E0LogY ^ 2) = N3.frac (95578437477141134630689) (3571592099209614368104225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082E0LogH0 = N3.frac (406407946785183866795789338013414569168700281014712820891875430560040621623168051793055959785975529549121843686353713562127612) (402756448428483002865553262683089138003858910312544628622995589247576908346358098864610930065566874985609127653405384345703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082E0LogH1 = N3.frac (38204206441166907983990361920204868004375349862104701264543335179119118692738111981554077467354355783) (112766642225917157963825034520032286234930573764539003659227415637081458498582868038239950836583203125) := rfl
  have hInt19 : (3571592099209614368104225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (112766642225917157963825034520032286234930573764539003659227415637081458498582868038239950836583203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (402756448428483002865553262683089138003858910312544628622995589247576908346358098864610930065566874985609127653405384345703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95578437477141134630689 : Int) * (38204206441166907983990361920204868004375349862104701264543335179119118692738111981554077467354355783 : Int) * (402756448428483002865553262683089138003858910312544628622995589247576908346358098864610930065566874985609127653405384345703125 : Int) = (3651498356700863930236075330325431164841370702168192268879841312463713276809952928445029720408654563512716032948329216424487 : Int) * 3571592099209614368104225 * 112766642225917157963825034520032286234930573764539003659227415637081458498582868038239950836583203125 := rfl
  have hBridge23 : ((q11EdgeS002G018082E0LogY ^ 2) * q11EdgeS002G018082E0LogH1) = N3.frac (3651498356700863930236075330325431164841370702168192268879841312463713276809952928445029720408654563512716032948329216424487) (402756448428483002865553262683089138003858910312544628622995589247576908346358098864610930065566874985609127653405384345703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (402756448428483002865553262683089138003858910312544628622995589247576908346358098864610930065566874985609127653405384345703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (402756448428483002865553262683089138003858910312544628622995589247576908346358098864610930065566874985609127653405384345703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 402756448428483002865553262683089138003858910312544628622995589247576908346358098864610930065566874985609127653405384345703125 + (3651498356700863930236075330325431164841370702168192268879841312463713276809952928445029720408654563512716032948329216424487 : Int) * 1) * (402756448428483002865553262683089138003858910312544628622995589247576908346358098864610930065566874985609127653405384345703125 : Int) = (406407946785183866795789338013414569168700281014712820891875430560040621623168051793055959785975529549121843686353713562127612 : Int) * 1 * 402756448428483002865553262683089138003858910312544628622995589247576908346358098864610930065566874985609127653405384345703125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G018082E0LogY ^ 2) * q11EdgeS002G018082E0LogH1)) = N3.frac (406407946785183866795789338013414569168700281014712820891875430560040621623168051793055959785975529549121843686353713562127612) (402756448428483002865553262683089138003858910312544628622995589247576908346358098864610930065566874985609127653405384345703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (402756448428483002865553262683089138003858910312544628622995589247576908346358098864610930065566874985609127653405384345703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (402756448428483002865553262683089138003858910312544628622995589247576908346358098864610930065566874985609127653405384345703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (406407946785183866795789338013414569168700281014712820891875430560040621623168051793055959785975529549121843686353713562127612 : Int) * 402756448428483002865553262683089138003858910312544628622995589247576908346358098864610930065566874985609127653405384345703125 = (406407946785183866795789338013414569168700281014712820891875430560040621623168051793055959785975529549121843686353713562127612 : Int) * 402756448428483002865553262683089138003858910312544628622995589247576908346358098864610930065566874985609127653405384345703125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G018082E0LogY ^ 2) * q11EdgeS002G018082E0LogH1)) = q11EdgeS002G018082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082E0LogY ^ 2) 0 5 q11EdgeS002G018082E0LogH1 q11EdgeS002G018082E0LogH0 q11EdgeS002G018082E0LogH1_exact hBridge32
theorem q11EdgeS002G018082E0LogP0_exact : (q11EdgeS002G018082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G018082E0LogP0 := by
  have hBridge1 : q11EdgeS002G018082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G018082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G018082E0LogP1_exact : (q11EdgeS002G018082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G018082E0LogP1 := by
  have hBridge1 : q11EdgeS002G018082E0LogP1 = N3.frac (95578437477141134630689) (3571592099209614368104225) := rfl
  have hBridge2 : q11EdgeS002G018082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G018082E0LogY = N3.frac (-309157625617) (1889865629935) := rfl
  have hInt4 : (1889865629935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1889865629935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3571592099209614368104225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-309157625617 : Int) * (-309157625617 : Int) * (3571592099209614368104225 : Int) = (95578437477141134630689 : Int) * 1889865629935 * 1889865629935 := rfl
  have hBridge8 : (q11EdgeS002G018082E0LogY * q11EdgeS002G018082E0LogY) = N3.frac (95578437477141134630689) (3571592099209614368104225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082E0LogY ^ 2) = (q11EdgeS002G018082E0LogY * q11EdgeS002G018082E0LogY) := pow_two q11EdgeS002G018082E0LogY
  have hBridge10 : (q11EdgeS002G018082E0LogY ^ 2) = N3.frac (95578437477141134630689) (3571592099209614368104225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3571592099209614368104225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3571592099209614368104225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (95578437477141134630689 : Int) * (3571592099209614368104225 : Int) = (95578437477141134630689 : Int) * 1 * 3571592099209614368104225 := rfl
  have hBridge15 : (q11EdgeS002G018082E0LogP0 * (q11EdgeS002G018082E0LogY ^ 2)) = N3.frac (95578437477141134630689) (3571592099209614368104225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3571592099209614368104225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3571592099209614368104225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (95578437477141134630689 : Int) * 3571592099209614368104225 = (95578437477141134630689 : Int) * 3571592099209614368104225 := rfl
  have hBridge19 : (q11EdgeS002G018082E0LogP0 * (q11EdgeS002G018082E0LogY ^ 2)) = q11EdgeS002G018082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082E0LogY ^ 2) 0 q11EdgeS002G018082E0LogP0 q11EdgeS002G018082E0LogP1 q11EdgeS002G018082E0LogP0_exact hBridge19
theorem q11EdgeS002G018082E0LogP2_exact : (q11EdgeS002G018082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G018082E0LogP2 := by
  have hBridge1 : q11EdgeS002G018082E0LogP2 = N3.frac (9135237710571776980479316062847285720420614721) (12756270123136539842959793420352283539020462850625) := rfl
  have hBridge2 : q11EdgeS002G018082E0LogP1 = N3.frac (95578437477141134630689) (3571592099209614368104225) := rfl
  have hBridge3 : q11EdgeS002G018082E0LogY = N3.frac (-309157625617) (1889865629935) := rfl
  have hInt4 : (1889865629935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1889865629935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3571592099209614368104225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-309157625617 : Int) * (-309157625617 : Int) * (3571592099209614368104225 : Int) = (95578437477141134630689 : Int) * 1889865629935 * 1889865629935 := rfl
  have hBridge8 : (q11EdgeS002G018082E0LogY * q11EdgeS002G018082E0LogY) = N3.frac (95578437477141134630689) (3571592099209614368104225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082E0LogY ^ 2) = (q11EdgeS002G018082E0LogY * q11EdgeS002G018082E0LogY) := pow_two q11EdgeS002G018082E0LogY
  have hBridge10 : (q11EdgeS002G018082E0LogY ^ 2) = N3.frac (95578437477141134630689) (3571592099209614368104225) := hBridge9.trans hBridge8
  have hInt11 : (3571592099209614368104225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3571592099209614368104225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12756270123136539842959793420352283539020462850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (95578437477141134630689 : Int) * (95578437477141134630689 : Int) * (12756270123136539842959793420352283539020462850625 : Int) = (9135237710571776980479316062847285720420614721 : Int) * 3571592099209614368104225 * 3571592099209614368104225 := rfl
  have hBridge15 : (q11EdgeS002G018082E0LogP1 * (q11EdgeS002G018082E0LogY ^ 2)) = N3.frac (9135237710571776980479316062847285720420614721) (12756270123136539842959793420352283539020462850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12756270123136539842959793420352283539020462850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12756270123136539842959793420352283539020462850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9135237710571776980479316062847285720420614721 : Int) * 12756270123136539842959793420352283539020462850625 = (9135237710571776980479316062847285720420614721 : Int) * 12756270123136539842959793420352283539020462850625 := rfl
  have hBridge19 : (q11EdgeS002G018082E0LogP1 * (q11EdgeS002G018082E0LogY ^ 2)) = q11EdgeS002G018082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082E0LogY ^ 2) 1 q11EdgeS002G018082E0LogP1 q11EdgeS002G018082E0LogP2 q11EdgeS002G018082E0LogP1_exact hBridge19
theorem q11EdgeS002G018082E0LogP3_exact : (q11EdgeS002G018082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G018082E0LogP3 := by
  have hBridge1 : q11EdgeS002G018082E0LogP3 = N3.frac (873131746358706506450067933419737520663109883436961925681390691772769) (45560193587178120302541969185275143896923430037240061623230645520606390625) := rfl
  have hBridge2 : q11EdgeS002G018082E0LogP2 = N3.frac (9135237710571776980479316062847285720420614721) (12756270123136539842959793420352283539020462850625) := rfl
  have hBridge3 : q11EdgeS002G018082E0LogY = N3.frac (-309157625617) (1889865629935) := rfl
  have hInt4 : (1889865629935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1889865629935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3571592099209614368104225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-309157625617 : Int) * (-309157625617 : Int) * (3571592099209614368104225 : Int) = (95578437477141134630689 : Int) * 1889865629935 * 1889865629935 := rfl
  have hBridge8 : (q11EdgeS002G018082E0LogY * q11EdgeS002G018082E0LogY) = N3.frac (95578437477141134630689) (3571592099209614368104225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082E0LogY ^ 2) = (q11EdgeS002G018082E0LogY * q11EdgeS002G018082E0LogY) := pow_two q11EdgeS002G018082E0LogY
  have hBridge10 : (q11EdgeS002G018082E0LogY ^ 2) = N3.frac (95578437477141134630689) (3571592099209614368104225) := hBridge9.trans hBridge8
  have hInt11 : (12756270123136539842959793420352283539020462850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3571592099209614368104225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45560193587178120302541969185275143896923430037240061623230645520606390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9135237710571776980479316062847285720420614721 : Int) * (95578437477141134630689 : Int) * (45560193587178120302541969185275143896923430037240061623230645520606390625 : Int) = (873131746358706506450067933419737520663109883436961925681390691772769 : Int) * 12756270123136539842959793420352283539020462850625 * 3571592099209614368104225 := rfl
  have hBridge15 : (q11EdgeS002G018082E0LogP2 * (q11EdgeS002G018082E0LogY ^ 2)) = N3.frac (873131746358706506450067933419737520663109883436961925681390691772769) (45560193587178120302541969185275143896923430037240061623230645520606390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45560193587178120302541969185275143896923430037240061623230645520606390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45560193587178120302541969185275143896923430037240061623230645520606390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (873131746358706506450067933419737520663109883436961925681390691772769 : Int) * 45560193587178120302541969185275143896923430037240061623230645520606390625 = (873131746358706506450067933419737520663109883436961925681390691772769 : Int) * 45560193587178120302541969185275143896923430037240061623230645520606390625 := rfl
  have hBridge19 : (q11EdgeS002G018082E0LogP2 * (q11EdgeS002G018082E0LogY ^ 2)) = q11EdgeS002G018082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082E0LogY ^ 2) 2 q11EdgeS002G018082E0LogP2 q11EdgeS002G018082E0LogP3 q11EdgeS002G018082E0LogP2_exact hBridge19
theorem q11EdgeS002G018082E0LogP4_exact : (q11EdgeS002G018082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G018082E0LogP4 := by
  have hBridge1 : q11EdgeS002G018082E0LogP4 = N3.frac (83452568028652681367896092860068553150652199670262527804353422315406577497627084983521907841) (162722427454425913367712892525299114336119154061383843664108824873133417746872825452005701062890625) := rfl
  have hBridge2 : q11EdgeS002G018082E0LogP3 = N3.frac (873131746358706506450067933419737520663109883436961925681390691772769) (45560193587178120302541969185275143896923430037240061623230645520606390625) := rfl
  have hBridge3 : q11EdgeS002G018082E0LogY = N3.frac (-309157625617) (1889865629935) := rfl
  have hInt4 : (1889865629935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1889865629935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3571592099209614368104225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-309157625617 : Int) * (-309157625617 : Int) * (3571592099209614368104225 : Int) = (95578437477141134630689 : Int) * 1889865629935 * 1889865629935 := rfl
  have hBridge8 : (q11EdgeS002G018082E0LogY * q11EdgeS002G018082E0LogY) = N3.frac (95578437477141134630689) (3571592099209614368104225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082E0LogY ^ 2) = (q11EdgeS002G018082E0LogY * q11EdgeS002G018082E0LogY) := pow_two q11EdgeS002G018082E0LogY
  have hBridge10 : (q11EdgeS002G018082E0LogY ^ 2) = N3.frac (95578437477141134630689) (3571592099209614368104225) := hBridge9.trans hBridge8
  have hInt11 : (45560193587178120302541969185275143896923430037240061623230645520606390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3571592099209614368104225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (162722427454425913367712892525299114336119154061383843664108824873133417746872825452005701062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (873131746358706506450067933419737520663109883436961925681390691772769 : Int) * (95578437477141134630689 : Int) * (162722427454425913367712892525299114336119154061383843664108824873133417746872825452005701062890625 : Int) = (83452568028652681367896092860068553150652199670262527804353422315406577497627084983521907841 : Int) * 45560193587178120302541969185275143896923430037240061623230645520606390625 * 3571592099209614368104225 := rfl
  have hBridge15 : (q11EdgeS002G018082E0LogP3 * (q11EdgeS002G018082E0LogY ^ 2)) = N3.frac (83452568028652681367896092860068553150652199670262527804353422315406577497627084983521907841) (162722427454425913367712892525299114336119154061383843664108824873133417746872825452005701062890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (162722427454425913367712892525299114336119154061383843664108824873133417746872825452005701062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (162722427454425913367712892525299114336119154061383843664108824873133417746872825452005701062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (83452568028652681367896092860068553150652199670262527804353422315406577497627084983521907841 : Int) * 162722427454425913367712892525299114336119154061383843664108824873133417746872825452005701062890625 = (83452568028652681367896092860068553150652199670262527804353422315406577497627084983521907841 : Int) * 162722427454425913367712892525299114336119154061383843664108824873133417746872825452005701062890625 := rfl
  have hBridge19 : (q11EdgeS002G018082E0LogP3 * (q11EdgeS002G018082E0LogY ^ 2)) = q11EdgeS002G018082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082E0LogY ^ 2) 3 q11EdgeS002G018082E0LogP3 q11EdgeS002G018082E0LogP4 q11EdgeS002G018082E0LogP3_exact hBridge19
theorem q11EdgeS002G018082E0LogP5_exact : (q11EdgeS002G018082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G018082E0LogP5 := by
  have hBridge1 : q11EdgeS002G018082E0LogP5 = N3.frac (7976266055633447498038632091413755923650194452960846895504315652621407155496423616549323300253767539270680228332449) (581178136260437233572226930278627904767473175054176953279935915220168698912493649155282727367340367944601915805779775390625) := rfl
  have hBridge2 : q11EdgeS002G018082E0LogP4 = N3.frac (83452568028652681367896092860068553150652199670262527804353422315406577497627084983521907841) (162722427454425913367712892525299114336119154061383843664108824873133417746872825452005701062890625) := rfl
  have hBridge3 : q11EdgeS002G018082E0LogY = N3.frac (-309157625617) (1889865629935) := rfl
  have hInt4 : (1889865629935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1889865629935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3571592099209614368104225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-309157625617 : Int) * (-309157625617 : Int) * (3571592099209614368104225 : Int) = (95578437477141134630689 : Int) * 1889865629935 * 1889865629935 := rfl
  have hBridge8 : (q11EdgeS002G018082E0LogY * q11EdgeS002G018082E0LogY) = N3.frac (95578437477141134630689) (3571592099209614368104225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082E0LogY ^ 2) = (q11EdgeS002G018082E0LogY * q11EdgeS002G018082E0LogY) := pow_two q11EdgeS002G018082E0LogY
  have hBridge10 : (q11EdgeS002G018082E0LogY ^ 2) = N3.frac (95578437477141134630689) (3571592099209614368104225) := hBridge9.trans hBridge8
  have hInt11 : (162722427454425913367712892525299114336119154061383843664108824873133417746872825452005701062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3571592099209614368104225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (581178136260437233572226930278627904767473175054176953279935915220168698912493649155282727367340367944601915805779775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (83452568028652681367896092860068553150652199670262527804353422315406577497627084983521907841 : Int) * (95578437477141134630689 : Int) * (581178136260437233572226930278627904767473175054176953279935915220168698912493649155282727367340367944601915805779775390625 : Int) = (7976266055633447498038632091413755923650194452960846895504315652621407155496423616549323300253767539270680228332449 : Int) * 162722427454425913367712892525299114336119154061383843664108824873133417746872825452005701062890625 * 3571592099209614368104225 := rfl
  have hBridge15 : (q11EdgeS002G018082E0LogP4 * (q11EdgeS002G018082E0LogY ^ 2)) = N3.frac (7976266055633447498038632091413755923650194452960846895504315652621407155496423616549323300253767539270680228332449) (581178136260437233572226930278627904767473175054176953279935915220168698912493649155282727367340367944601915805779775390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (581178136260437233572226930278627904767473175054176953279935915220168698912493649155282727367340367944601915805779775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (581178136260437233572226930278627904767473175054176953279935915220168698912493649155282727367340367944601915805779775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7976266055633447498038632091413755923650194452960846895504315652621407155496423616549323300253767539270680228332449 : Int) * 581178136260437233572226930278627904767473175054176953279935915220168698912493649155282727367340367944601915805779775390625 = (7976266055633447498038632091413755923650194452960846895504315652621407155496423616549323300253767539270680228332449 : Int) * 581178136260437233572226930278627904767473175054176953279935915220168698912493649155282727367340367944601915805779775390625 := rfl
  have hBridge19 : (q11EdgeS002G018082E0LogP4 * (q11EdgeS002G018082E0LogY ^ 2)) = q11EdgeS002G018082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082E0LogY ^ 2) 4 q11EdgeS002G018082E0LogP4 q11EdgeS002G018082E0LogP5 q11EdgeS002G018082E0LogP4_exact hBridge19
theorem q11EdgeS002G018082E0LogP6_exact : (q11EdgeS002G018082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G018082E0LogP6 := by
  have hBridge1 : q11EdgeS002G018082E0LogP6 = N3.frac (762359046499404592685286510820386972478414920271389278805870451496921288727413745845092209283546005478409030524568884475222687383929927361) (2075731239701146317500205975388826094240431628191230373202835809518649257387950773150432539392216902136323769519642503761394761712420209590087890625) := rfl
  have hBridge2 : q11EdgeS002G018082E0LogP5 = N3.frac (7976266055633447498038632091413755923650194452960846895504315652621407155496423616549323300253767539270680228332449) (581178136260437233572226930278627904767473175054176953279935915220168698912493649155282727367340367944601915805779775390625) := rfl
  have hBridge3 : q11EdgeS002G018082E0LogY = N3.frac (-309157625617) (1889865629935) := rfl
  have hInt4 : (1889865629935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1889865629935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3571592099209614368104225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-309157625617 : Int) * (-309157625617 : Int) * (3571592099209614368104225 : Int) = (95578437477141134630689 : Int) * 1889865629935 * 1889865629935 := rfl
  have hBridge8 : (q11EdgeS002G018082E0LogY * q11EdgeS002G018082E0LogY) = N3.frac (95578437477141134630689) (3571592099209614368104225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082E0LogY ^ 2) = (q11EdgeS002G018082E0LogY * q11EdgeS002G018082E0LogY) := pow_two q11EdgeS002G018082E0LogY
  have hBridge10 : (q11EdgeS002G018082E0LogY ^ 2) = N3.frac (95578437477141134630689) (3571592099209614368104225) := hBridge9.trans hBridge8
  have hInt11 : (581178136260437233572226930278627904767473175054176953279935915220168698912493649155282727367340367944601915805779775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3571592099209614368104225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2075731239701146317500205975388826094240431628191230373202835809518649257387950773150432539392216902136323769519642503761394761712420209590087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7976266055633447498038632091413755923650194452960846895504315652621407155496423616549323300253767539270680228332449 : Int) * (95578437477141134630689 : Int) * (2075731239701146317500205975388826094240431628191230373202835809518649257387950773150432539392216902136323769519642503761394761712420209590087890625 : Int) = (762359046499404592685286510820386972478414920271389278805870451496921288727413745845092209283546005478409030524568884475222687383929927361 : Int) * 581178136260437233572226930278627904767473175054176953279935915220168698912493649155282727367340367944601915805779775390625 * 3571592099209614368104225 := rfl
  have hBridge15 : (q11EdgeS002G018082E0LogP5 * (q11EdgeS002G018082E0LogY ^ 2)) = N3.frac (762359046499404592685286510820386972478414920271389278805870451496921288727413745845092209283546005478409030524568884475222687383929927361) (2075731239701146317500205975388826094240431628191230373202835809518649257387950773150432539392216902136323769519642503761394761712420209590087890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2075731239701146317500205975388826094240431628191230373202835809518649257387950773150432539392216902136323769519642503761394761712420209590087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2075731239701146317500205975388826094240431628191230373202835809518649257387950773150432539392216902136323769519642503761394761712420209590087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (762359046499404592685286510820386972478414920271389278805870451496921288727413745845092209283546005478409030524568884475222687383929927361 : Int) * 2075731239701146317500205975388826094240431628191230373202835809518649257387950773150432539392216902136323769519642503761394761712420209590087890625 = (762359046499404592685286510820386972478414920271389278805870451496921288727413745845092209283546005478409030524568884475222687383929927361 : Int) * 2075731239701146317500205975388826094240431628191230373202835809518649257387950773150432539392216902136323769519642503761394761712420209590087890625 := rfl
  have hBridge19 : (q11EdgeS002G018082E0LogP5 * (q11EdgeS002G018082E0LogY ^ 2)) = q11EdgeS002G018082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082E0LogY ^ 2) 5 q11EdgeS002G018082E0LogP5 q11EdgeS002G018082E0LogP6 q11EdgeS002G018082E0LogP5_exact hBridge19
def q11EdgeS002G018082E0LogPositive : QI := ⟨((961688452827 : Rat) / 549755813888), ((240422113241 : Rat) / 137438953472)⟩
theorem q11EdgeS002G018082E0LogPositive_exact : logPos q11EdgeS002G018082E0LogArgument q11EdgeS002G018082E0LogK = q11EdgeS002G018082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G018082E0LogArgument q11EdgeS002G018082E0LogK q11EdgeS002G018082E0LogDown q11EdgeS002G018082E0LogUp q11EdgeS002G018082E0LogY q11EdgeS002G018082E0LogH0 q11EdgeS002G018082E0LogP6 q11EdgeS002G018082E0LogPositive
    q11EdgeS002G018082E0LogDown_exact q11EdgeS002G018082E0LogUp_exact q11EdgeS002G018082E0LogY_exact q11EdgeS002G018082E0LogH0_exact q11EdgeS002G018082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082E0LogDown = N3.frac (790354002159) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G018082E0LogUp = N3.frac (49397125135) (68719476736) := rfl
  have hBridge6 : q11EdgeS002G018082E0LogY = N3.frac (-309157625617) (1889865629935) := rfl
  have hBridge7 : q11EdgeS002G018082E0LogH0 = N3.frac (406407946785183866795789338013414569168700281014712820891875430560040621623168051793055959785975529549121843686353713562127612) (402756448428483002865553262683089138003858910312544628622995589247576908346358098864610930065566874985609127653405384345703125) := rfl
  have hBridge8 : q11EdgeS002G018082E0LogP6 = N3.frac (762359046499404592685286510820386972478414920271389278805870451496921288727413745845092209283546005478409030524568884475222687383929927361) (2075731239701146317500205975388826094240431628191230373202835809518649257387950773150432539392216902136323769519642503761394761712420209590087890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (790354002159 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 790354002158 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G018082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1889865629935 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1889865629934 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-309157625617 : Int) * 1 < (0 : Int) * 1889865629935 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 309157625616 rfl
  have hBridge16 : q11EdgeS002G018082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G018082E0LogY) = N3.frac (309157625617) (1889865629935) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-309157625617) (1889865629935))
  have hInt18 : (1889865629935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (402756448428483002865553262683089138003858910312544628622995589247576908346358098864610930065566874985609127653405384345703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (761155569119678371006949226892870782065418967998679822305398190900098446564349807673856943627048773047547588092388795034413024138623046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-309157625617 : Int) * (406407946785183866795789338013414569168700281014712820891875430560040621623168051793055959785975529549121843686353713562127612 : Int) * (761155569119678371006949226892870782065418967998679822305398190900098446564349807673856943627048773047547588092388795034413024138623046875 : Int) = (-125644115859987532613361037553551487898870392392429279150060400398081719140087343409712859975843230211470731761502536549277903740674236604 : Int) * 1889865629935 * 402756448428483002865553262683089138003858910312544628622995589247576908346358098864610930065566874985609127653405384345703125 := rfl
  have hBridge22 : (q11EdgeS002G018082E0LogY * q11EdgeS002G018082E0LogH0) = N3.frac (-125644115859987532613361037553551487898870392392429279150060400398081719140087343409712859975843230211470731761502536549277903740674236604) (761155569119678371006949226892870782065418967998679822305398190900098446564349807673856943627048773047547588092388795034413024138623046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (761155569119678371006949226892870782065418967998679822305398190900098446564349807673856943627048773047547588092388795034413024138623046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (761155569119678371006949226892870782065418967998679822305398190900098446564349807673856943627048773047547588092388795034413024138623046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-125644115859987532613361037553551487898870392392429279150060400398081719140087343409712859975843230211470731761502536549277903740674236604 : Int) * (761155569119678371006949226892870782065418967998679822305398190900098446564349807673856943627048773047547588092388795034413024138623046875 : Int) = (-251288231719975065226722075107102975797740784784858558300120800796163438280174686819425719951686460422941463523005073098555807481348473208 : Int) * 1 * 761155569119678371006949226892870782065418967998679822305398190900098446564349807673856943627048773047547588092388795034413024138623046875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G018082E0LogY * q11EdgeS002G018082E0LogH0)) = N3.frac (-251288231719975065226722075107102975797740784784858558300120800796163438280174686819425719951686460422941463523005073098555807481348473208) (761155569119678371006949226892870782065418967998679822305398190900098446564349807673856943627048773047547588092388795034413024138623046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1889865629935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2075731239701146317500205975388826094240431628191230373202835809518649257387950773150432539392216902136323769519642503761394761712420209590087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3922853126893565366464132280170454933151858994357917293895682440684337747943799540578712475576193697792017767928352932727028918277852238710396179548031005859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (309157625617 : Int) * (762359046499404592685286510820386972478414920271389278805870451496921288727413745845092209283546005478409030524568884475222687383929927361 : Int) * (3922853126893565366464132280170454933151858994357917293895682440684337747943799540578712475576193697792017767928352932727028918277852238710396179548031005859375 : Int) = (235689112683396019478808183816589415168545882534849070693532929865687949008506941202636606514525927759889810035706592306918219098945637625234042806737 : Int) * 1889865629935 * 2075731239701146317500205975388826094240431628191230373202835809518649257387950773150432539392216902136323769519642503761394761712420209590087890625 := rfl
  have hBridge32 : ((-q11EdgeS002G018082E0LogY) * q11EdgeS002G018082E0LogP6) = N3.frac (235689112683396019478808183816589415168545882534849070693532929865687949008506941202636606514525927759889810035706592306918219098945637625234042806737) (3922853126893565366464132280170454933151858994357917293895682440684337747943799540578712475576193697792017767928352932727028918277852238710396179548031005859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1889865629935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1889865629935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3571592099209614368104225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-309157625617 : Int) * (-309157625617 : Int) * (3571592099209614368104225 : Int) = (95578437477141134630689 : Int) * 1889865629935 * 1889865629935 := rfl
  have hBridge37 : (q11EdgeS002G018082E0LogY * q11EdgeS002G018082E0LogY) = N3.frac (95578437477141134630689) (3571592099209614368104225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G018082E0LogY ^ 2) = (q11EdgeS002G018082E0LogY * q11EdgeS002G018082E0LogY) := pow_two q11EdgeS002G018082E0LogY
  have hBridge39 : (q11EdgeS002G018082E0LogY ^ 2) = N3.frac (95578437477141134630689) (3571592099209614368104225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3571592099209614368104225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3571592099209614368104225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3571592099209614368104225 - (95578437477141134630689 : Int) * 1) * (3571592099209614368104225 : Int) = (3476013661732473233473536 : Int) * 1 * 3571592099209614368104225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G018082E0LogY ^ 2)) = N3.frac (3476013661732473233473536) (3571592099209614368104225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3922853126893565366464132280170454933151858994357917293895682440684337747943799540578712475576193697792017767928352932727028918277852238710396179548031005859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3571592099209614368104225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3817874685373387940022889152270269848123186787804576046095618198008010766347350323169387348873625656322099136301505041887700512393830798211375798681600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3476013661732473233473536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (235689112683396019478808183816589415168545882534849070693532929865687949008506941202636606514525927759889810035706592306918219098945637625234042806737 : Int) * 3571592099209614368104225 * (3817874685373387940022889152270269848123186787804576046095618198008010766347350323169387348873625656322099136301505041887700512393830798211375798681600000000000 : Int) = (235689112683396019478808183816589415168545882534849070693532929865687949008506941202636606514525927759889810035706592306918219098945637625234042806737 : Int) * 3922853126893565366464132280170454933151858994357917293895682440684337747943799540578712475576193697792017767928352932727028918277852238710396179548031005859375 * (3476013661732473233473536 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G018082E0LogY) * q11EdgeS002G018082E0LogP6) / ((1 : Rat) - (q11EdgeS002G018082E0LogY ^ 2))) = N3.frac (235689112683396019478808183816589415168545882534849070693532929865687949008506941202636606514525927759889810035706592306918219098945637625234042806737) (3817874685373387940022889152270269848123186787804576046095618198008010766347350323169387348873625656322099136301505041887700512393830798211375798681600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3817874685373387940022889152270269848123186787804576046095618198008010766347350323169387348873625656322099136301505041887700512393830798211375798681600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1908937342686693970011444576135134924061593393902288023047809099004005383173675161584693674436812828161049568150752520943850256196915399105687899340800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (235689112683396019478808183816589415168545882534849070693532929865687949008506941202636606514525927759889810035706592306918219098945637625234042806737 : Int) * (1908937342686693970011444576135134924061593393902288023047809099004005383173675161584693674436812828161049568150752520943850256196915399105687899340800000000000 : Int) = (235689112683396019478808183816589415168545882534849070693532929865687949008506941202636606514525927759889810035706592306918219098945637625234042806737 : Int) * 1 * 3817874685373387940022889152270269848123186787804576046095618198008010766347350323169387348873625656322099136301505041887700512393830798211375798681600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G018082E0LogY) * q11EdgeS002G018082E0LogP6) / ((1 : Rat) - (q11EdgeS002G018082E0LogY ^ 2)))) = N3.frac (235689112683396019478808183816589415168545882534849070693532929865687949008506941202636606514525927759889810035706592306918219098945637625234042806737) (1908937342686693970011444576135134924061593393902288023047809099004005383173675161584693674436812828161049568150752520943850256196915399105687899340800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS002G018082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G018082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G018082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G018082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((49397125135 : Int) * 1099511627776 - (790354002159 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G018082E0LogUp - q11EdgeS002G018082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (790354002159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (790354002159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (790354002159 : Int) = (1 : Int) * 1099511627776 * (790354002159 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G018082E0LogUp - q11EdgeS002G018082E0LogDown) / q11EdgeS002G018082E0LogDown) = N3.frac (1) (790354002159) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (761155569119678371006949226892870782065418967998679822305398190900098446564349807673856943627048773047547588092388795034413024138623046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1908937342686693970011444576135134924061593393902288023047809099004005383173675161584693674436812828161049568150752520943850256196915399105687899340800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (29397635077375087138176246472481077830548538266095235554936260124661682900874597488404282586326917553680163349521588822535293945432497146227593649848320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-251288231719975065226722075107102975797740784784858558300120800796163438280174686819425719951686460422941463523005073098555807481348473208 : Int) * 1908937342686693970011444576135134924061593393902288023047809099004005383173675161584693674436812828161049568150752520943850256196915399105687899340800000000000 - (235689112683396019478808183816589415168545882534849070693532929865687949008506941202636606514525927759889810035706592306918219098945637625234042806737 : Int) * 761155569119678371006949226892870782065418967998679822305398190900098446564349807673856943627048773047547588092388795034413024138623046875) * (29397635077375087138176246472481077830548538266095235554936260124661682900874597488404282586326917553680163349521588822535293945432497146227593649848320000000000 : Int) = (-9705348075754376301204624323577102595665131919744921658577413237873907535082020725953318064472275309356680711954070882796200308357468638613619716203776171146233 : Int) * 761155569119678371006949226892870782065418967998679822305398190900098446564349807673856943627048773047547588092388795034413024138623046875 * 1908937342686693970011444576135134924061593393902288023047809099004005383173675161584693674436812828161049568150752520943850256196915399105687899340800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G018082E0LogY * q11EdgeS002G018082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G018082E0LogY) * q11EdgeS002G018082E0LogP6) / ((1 : Rat) - (q11EdgeS002G018082E0LogY ^ 2))))) = N3.frac (-9705348075754376301204624323577102595665131919744921658577413237873907535082020725953318064472275309356680711954070882796200308357468638613619716203776171146233) (29397635077375087138176246472481077830548538266095235554936260124661682900874597488404282586326917553680163349521588822535293945432497146227593649848320000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G018082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (29397635077375087138176246472481077830548538266095235554936260124661682900874597488404282586326917553680163349521588822535293945432497146227593649848320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1435431400262455426668762034789115128444752845024181423580872076399496235394267455488490360660494021175789226050858829225356149679321149718144221184000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-9705348075754376301204624323577102595665131919744921658577413237873907535082020725953318064472275309356680711954070882796200308357468638613619716203776171146233 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 29397635077375087138176246472481077830548538266095235554936260124661682900874597488404282586326917553680163349521588822535293945432497146227593649848320000000000) * (1435431400262455426668762034789115128444752845024181423580872076399496235394267455488490360660494021175789226050858829225356149679321149718144221184000000000000000000000 : Int) = (2511001734925961799981705085148380058666493908279568643221644637558009080417664780045737761284870816361680831072291179833607693083656289317296474552010419812966440066059 : Int) * 29397635077375087138176246472481077830548538266095235554936260124661682900874597488404282586326917553680163349521588822535293945432497146227593649848320000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G018082E0LogY * q11EdgeS002G018082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G018082E0LogY) * q11EdgeS002G018082E0LogP6) / ((1 : Rat) - (q11EdgeS002G018082E0LogY ^ 2))))) + ((q11EdgeS002G018082E0LogK : Rat) * L2.lo)) = N3.frac (2511001734925961799981705085148380058666493908279568643221644637558009080417664780045737761284870816361680831072291179833607693083656289317296474552010419812966440066059) (1435431400262455426668762034789115128444752845024181423580872076399496235394267455488490360660494021175789226050858829225356149679321149718144221184000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (761155569119678371006949226892870782065418967998679822305398190900098446564349807673856943627048773047547588092388795034413024138623046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1908937342686693970011444576135134924061593393902288023047809099004005383173675161584693674436812828161049568150752520943850256196915399105687899340800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (48996058462291811896960410787468463050914230443492059258227100207769471501457662480673804310544862589466938915869314704225489909054161910379322749747200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-251288231719975065226722075107102975797740784784858558300120800796163438280174686819425719951686460422941463523005073098555807481348473208 : Int) * 1908937342686693970011444576135134924061593393902288023047809099004005383173675161584693674436812828161049568150752520943850256196915399105687899340800000000000 + (235689112683396019478808183816589415168545882534849070693532929865687949008506941202636606514525927759889810035706592306918219098945637625234042806737 : Int) * 761155569119678371006949226892870782065418967998679822305398190900098446564349807673856943627048773047547588092388795034413024138623046875) * (48996058462291811896960410787468463050914230443492059258227100207769471501457662480673804310544862589466938915869314704225489909054161910379322749747200000000000 : Int) = (-16175580114158586050926711539383017556856963220922847460840103100855155492031386494152173792385113047848803561582441222827395442173979150610156795577612754497889 : Int) * 761155569119678371006949226892870782065418967998679822305398190900098446564349807673856943627048773047547588092388795034413024138623046875 * 1908937342686693970011444576135134924061593393902288023047809099004005383173675161584693674436812828161049568150752520943850256196915399105687899340800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G018082E0LogY * q11EdgeS002G018082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G018082E0LogY) * q11EdgeS002G018082E0LogP6) / ((1 : Rat) - (q11EdgeS002G018082E0LogY ^ 2))))) = N3.frac (-16175580114158586050926711539383017556856963220922847460840103100855155492031386494152173792385113047848803561582441222827395442173979150610156795577612754497889) (48996058462291811896960410787468463050914230443492059258227100207769471501457662480673804310544862589466938915869314704225489909054161910379322749747200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (48996058462291811896960410787468463050914230443492059258227100207769471501457662480673804310544862589466938915869314704225489909054161910379322749747200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (790354002159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (146988175386875435690881232362405389152742691330476177774681300623308414504372987442021412931634587768400816747607944112676469727162485731137968249241600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-16175580114158586050926711539383017556856963220922847460840103100855155492031386494152173792385113047848803561582441222827395442173979150610156795577612754497889 : Int) * 790354002159 + (1 : Int) * 48996058462291811896960410787468463050914230443492059258227100207769471501457662480673804310544862589466938915869314704225489909054161910379322749747200000000000) * (146988175386875435690881232362405389152742691330476177774681300623308414504372987442021412931634587768400816747607944112676469727162485731137968249241600000000000 : Int) = (-48526740342289780508603791230358068050866719638688902614337274968245009854345623297216384218984993591500291425654778636298122957920926187362169896390438263493667 : Int) * 48996058462291811896960410787468463050914230443492059258227100207769471501457662480673804310544862589466938915869314704225489909054161910379322749747200000000000 * 790354002159 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G018082E0LogY * q11EdgeS002G018082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G018082E0LogY) * q11EdgeS002G018082E0LogP6) / ((1 : Rat) - (q11EdgeS002G018082E0LogY ^ 2))))) + ((q11EdgeS002G018082E0LogUp - q11EdgeS002G018082E0LogDown) / q11EdgeS002G018082E0LogDown)) = N3.frac (-48526740342289780508603791230358068050866719638688902614337274968245009854345623297216384218984993591500291425654778636298122957920926187362169896390438263493667) (146988175386875435690881232362405389152742691330476177774681300623308414504372987442021412931634587768400816747607944112676469727162485731137968249241600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G018082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (146988175386875435690881232362405389152742691330476177774681300623308414504372987442021412931634587768400816747607944112676469727162485731137968249241600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1435431400262455426668762034789115128444752845024181423580872076399496235394267455488490360660494021175789226050858829225356149679321149718144221184000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-48526740342289780508603791230358068050866719638688902614337274968245009854345623297216384218984993591500291425654778636298122957920926187362169896390438263493667 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 146988175386875435690881232362405389152742691330476177774681300623308414504372987442021412931634587768400816747607944112676469727162485731137968249241600000000000) * (1435431400262455426668762034789115128444752845024181423580872076399496235394267455488490360660494021175789226050858829225356149679321149718144221184000000000000000000000 : Int) = (2511001735282232317538934527664865129316216404931159676874066700986875841690990212022496856469338608525832944088995081601069421932379344376319502811873017951940189135861 : Int) * 146988175386875435690881232362405389152742691330476177774681300623308414504372987442021412931634587768400816747607944112676469727162485731137968249241600000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G018082E0LogY * q11EdgeS002G018082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G018082E0LogY) * q11EdgeS002G018082E0LogP6) / ((1 : Rat) - (q11EdgeS002G018082E0LogY ^ 2))))) + ((q11EdgeS002G018082E0LogUp - q11EdgeS002G018082E0LogDown) / q11EdgeS002G018082E0LogDown)) + ((q11EdgeS002G018082E0LogK : Rat) * L2.hi)) = N3.frac (2511001735282232317538934527664865129316216404931159676874066700986875841690990212022496856469338608525832944088995081601069421932379344376319502811873017951940189135861) (1435431400262455426668762034789115128444752845024181423580872076399496235394267455488490360660494021175789226050858829225356149679321149718144221184000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1435431400262455426668762034789115128444752845024181423580872076399496235394267455488490360660494021175789226050858829225356149679321149718144221184000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1923376905654 : Int) * 1435431400262455426668762034789115128444752845024181423580872076399496235394267455488490360660494021175789226050858829225356149679321149718144221184000000000000000000000 ≤ (2511001734925961799981705085148380058666493908279568643221644637558009080417664780045737761284870816361680831072291179833607693083656289317296474552010419812966440066059 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1414487522015653495911086605067608447833485300471881669151158878767357025265360742170982447652632140658973284046806446694766272758760086083460887531851988292476059254784 rfl
  have hInt115 : (2511001734925961799981705085148380058666493908279568643221644637558009080417664780045737761284870816361680831072291179833607693083656289317296474552010419812966440066059 : Int) * 1099511627776 < ((1923376905654 : Int)+1) * 1435431400262455426668762034789115128444752845024181423580872076399496235394267455488490360660494021175789226050858829225356149679321149718144221184000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20943878246801930757675429721506680611267544552299754429713197632139210128906713317507913007861880516815942004052382530589876920561063634683333652148011707523940745215 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G018082E0LogY * q11EdgeS002G018082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G018082E0LogY) * q11EdgeS002G018082E0LogP6) / ((1 : Rat) - (q11EdgeS002G018082E0LogY ^ 2))))) + ((q11EdgeS002G018082E0LogK : Rat) * L2.lo))) = N3.frac (1923376905654) 1099511627776 := root129_rdn_cert (1923376905654 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1435431400262455426668762034789115128444752845024181423580872076399496235394267455488490360660494021175789226050858829225356149679321149718144221184000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1923376905928 : Int)-1) * 1435431400262455426668762034789115128444752845024181423580872076399496235394267455488490360660494021175789226050858829225356149679321149718144221184000000000000000000000 < (2511001735282232317538934527664865129316216404931159676874066700986875841690990212022496856469338608525832944088995081601069421932379344376319502811873017951940189135861 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1265291938312653593352572851717922598493525560291330597223094696360128923975099541100219141989511937534539482714594986415162137270167771300462510183427094163838925275135 rfl
  have hInt119 : (2511001735282232317538934527664865129316216404931159676874066700986875841690990212022496856469338608525832944088995081601069421932379344376319502811873017951940189135861 : Int) * 1099511627776 ≤ (1923376905928 : Int) * 1435431400262455426668762034789115128444752845024181423580872076399496235394267455488490360660494021175789226050858829225356149679321149718144221184000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 170139461949801833316189183071192529951227284732850826357777380039367311419167914388271218670982083641249743336263842810194012409153378417681711000572905836161074724864 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G018082E0LogY * q11EdgeS002G018082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G018082E0LogY) * q11EdgeS002G018082E0LogP6) / ((1 : Rat) - (q11EdgeS002G018082E0LogY ^ 2))))) + ((q11EdgeS002G018082E0LogUp - q11EdgeS002G018082E0LogDown) / q11EdgeS002G018082E0LogDown)) + ((q11EdgeS002G018082E0LogK : Rat) * L2.hi))) = N3.frac (1923376905928) 1099511627776 := root129_rup_cert (1923376905928 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G018082E0LogPositive.lo = N3.frac (961688452827) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G018082E0LogPositive.hi = N3.frac (240422113241) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1923376905654 : Int) * 549755813888 = (961688452827 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G018082E0LogY * q11EdgeS002G018082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G018082E0LogY) * q11EdgeS002G018082E0LogP6) / ((1 : Rat) - (q11EdgeS002G018082E0LogY ^ 2))))) + ((q11EdgeS002G018082E0LogK : Rat) * L2.lo))) = q11EdgeS002G018082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1923376905928 : Int) * 137438953472 = (240422113241 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G018082E0LogY * q11EdgeS002G018082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G018082E0LogY) * q11EdgeS002G018082E0LogP6) / ((1 : Rat) - (q11EdgeS002G018082E0LogY ^ 2))))) + ((q11EdgeS002G018082E0LogUp - q11EdgeS002G018082E0LogDown) / q11EdgeS002G018082E0LogDown)) + ((q11EdgeS002G018082E0LogK : Rat) * L2.hi))) = q11EdgeS002G018082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G018082E0LogValue : QI := ⟨((961688452827 : Rat) / 549755813888), ((240422113241 : Rat) / 137438953472)⟩
theorem q11EdgeS002G018082E0LogValue_exact : logI q11EdgeS002G018082E0LogArgument = q11EdgeS002G018082E0LogValue := by
  refine q11LogI082_exact q11EdgeS002G018082E0LogArgument q11EdgeS002G018082E0LogK q11EdgeS002G018082E0LogPositive q11EdgeS002G018082E0LogValue q11EdgeS002G018082E0LogK_exact q11EdgeS002G018082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082E0LogArgument = N3.frac (35502108384304800945473742589306611695041) (6173654601676642407004213614276025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6173654601676642407004213614276025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6173654601676642407004213614276024999999 rfl
  have hInt7 : (0 : Int) * 6173654601676642407004213614276025000000 < (35502108384304800945473742589306611695041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35502108384304800945473742589306611695040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G018082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G018082E0LogPositive.lo = N3.frac (961688452827) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G018082E0LogPositive.hi = N3.frac (240422113241) (137438953472) := rfl
  have hBridge11 : q11EdgeS002G018082E0LogValue.lo = N3.frac (961688452827) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G018082E0LogValue.hi = N3.frac (240422113241) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (961688452827 : Int) * 549755813888 = (961688452827 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G018082E0LogPositive.lo = q11EdgeS002G018082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (240422113241 : Int) * 137438953472 = (240422113241 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS002G018082E0LogPositive.hi = q11EdgeS002G018082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G018082E0AtanMagnitude : Rat := ((187932769399065476321 : Rat) / 13541882081250000000)
def q11EdgeS002G018082E0AtanReduced : Rat := ((13541882081250000000 : Rat) / 187932769399065476321)
def q11EdgeS002G018082E0AtanRatio : Rat := ((13541882081250000000 : Rat) / 187932769399065476321)
def q11EdgeS002G018082E0AtanDown : Rat := ((39613785445 : Rat) / 549755813888)
def q11EdgeS002G018082E0AtanUp : Rat := ((79227570891 : Rat) / 1099511627776)
def q11EdgeS002G018082E0AtanIndex : Nat := 0
theorem q11EdgeS002G018082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G018082E0AtanArgument = q11EdgeS002G018082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS002G018082E0AtanArgument = N3.frac (187932769399065476321) (13541882081250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13541882081250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13541882081249999999 rfl
  have hInt5 : (0 : Int) * 13541882081250000000 ≤ (187932769399065476321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187932769399065476321 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G018082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G018082E0AtanMagnitude = N3.frac (187932769399065476321) (13541882081250000000) := rfl
  have hInt8 : (13541882081250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13541882081250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (187932769399065476321 : Int) * 13541882081250000000 = (187932769399065476321 : Int) * 13541882081250000000 := rfl
  have hBridge11 : q11EdgeS002G018082E0AtanArgument = q11EdgeS002G018082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G018082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS002G018082E0AtanMagnitude = q11EdgeS002G018082E0AtanReduced := by
  have hBridge1 : q11EdgeS002G018082E0AtanMagnitude = N3.frac (187932769399065476321) (13541882081250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13541882081250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13541882081249999999 rfl
  have hInt5 : (1 : Int) * 13541882081250000000 < (187932769399065476321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 174390887317815476320 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G018082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (13541882081250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (187932769399065476321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (187932769399065476321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 13541882081250000000 * (187932769399065476321 : Int) = (13541882081250000000 : Int) * 1 * (187932769399065476321 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G018082E0AtanMagnitude) = N3.frac (13541882081250000000) (187932769399065476321) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G018082E0AtanReduced = N3.frac (13541882081250000000) (187932769399065476321) := rfl
  have hInt14 : (187932769399065476321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (187932769399065476321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (13541882081250000000 : Int) * 187932769399065476321 = (13541882081250000000 : Int) * 187932769399065476321 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G018082E0AtanMagnitude) = q11EdgeS002G018082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G018082E0AtanIndex_exact : atIdx q11EdgeS002G018082E0AtanReduced = q11EdgeS002G018082E0AtanIndex := by
  have hBridge1 : q11EdgeS002G018082E0AtanReduced = N3.frac (13541882081250000000) (187932769399065476321) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (187932769399065476321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187932769399065476320 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (13541882081250000000 : Int) * 8 < (1 : Int) * 187932769399065476321 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79597712749065476320 rfl
  have hBridge13 : q11EdgeS002G018082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G018082E0AtanIndex]
theorem q11EdgeS002G018082E0AtanRatio_exact : (q11EdgeS002G018082E0AtanReduced - (q11EdgeS002G018082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS002G018082E0AtanReduced * ((q11EdgeS002G018082E0AtanIndex : Rat) / 4)) = q11EdgeS002G018082E0AtanRatio := by
  have hBridge1 : q11EdgeS002G018082E0AtanReduced = N3.frac (13541882081250000000) (187932769399065476321) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G018082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G018082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G018082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G018082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (187932769399065476321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (187932769399065476321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((13541882081250000000 : Int) * 1 - (0 : Int) * 187932769399065476321) * (187932769399065476321 : Int) = (13541882081250000000 : Int) * 187932769399065476321 * 1 := rfl
  have hBridge16 : (q11EdgeS002G018082E0AtanReduced - ((q11EdgeS002G018082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (13541882081250000000) (187932769399065476321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (187932769399065476321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13541882081250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 187932769399065476321 * 1 := rfl
  have hBridge22 : (q11EdgeS002G018082E0AtanReduced * ((q11EdgeS002G018082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G018082E0AtanReduced * ((q11EdgeS002G018082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (187932769399065476321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (187932769399065476321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (13541882081250000000 : Int) * 1 * (187932769399065476321 : Int) = (13541882081250000000 : Int) * 187932769399065476321 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G018082E0AtanReduced - ((q11EdgeS002G018082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G018082E0AtanReduced * ((q11EdgeS002G018082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (13541882081250000000) (187932769399065476321) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G018082E0AtanRatio = N3.frac (13541882081250000000) (187932769399065476321) := rfl
  have hInt35 : (187932769399065476321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (187932769399065476321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (13541882081250000000 : Int) * 187932769399065476321 = (13541882081250000000 : Int) * 187932769399065476321 := rfl
  have hBridge38 : ((q11EdgeS002G018082E0AtanReduced - ((q11EdgeS002G018082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G018082E0AtanReduced * ((q11EdgeS002G018082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G018082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G018082E0AtanDown_exact : rdn q11EdgeS002G018082E0AtanRatio = q11EdgeS002G018082E0AtanDown := by
  have hBridge1 : q11EdgeS002G018082E0AtanRatio = N3.frac (13541882081250000000) (187932769399065476321) := rfl
  have hInt2 : 0 < (187932769399065476321 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (79227570890 : Int) * 187932769399065476321 ≤ (13541882081250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187351463826356104310 rfl
  have hInt4 : (13541882081250000000 : Int) * 1099511627776 < ((79227570890 : Int)+1) * 187932769399065476321 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 581305572709372010 rfl
  have hBridge5 : (rdn q11EdgeS002G018082E0AtanRatio) = N3.frac (79227570890) 1099511627776 := root129_rdn_cert (79227570890 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G018082E0AtanDown = N3.frac (39613785445) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (79227570890 : Int) * 549755813888 = (39613785445 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G018082E0AtanRatio) = q11EdgeS002G018082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G018082E0AtanUp_exact : rup q11EdgeS002G018082E0AtanRatio = q11EdgeS002G018082E0AtanUp := by
  have hBridge1 : q11EdgeS002G018082E0AtanRatio = N3.frac (13541882081250000000) (187932769399065476321) := rfl
  have hInt2 : 0 < (187932769399065476321 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((79227570891 : Int)-1) * 187932769399065476321 < (13541882081250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187351463826356104309 rfl
  have hInt4 : (13541882081250000000 : Int) * 1099511627776 ≤ (79227570891 : Int) * 187932769399065476321 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 581305572709372011 rfl
  have hBridge5 : (rup q11EdgeS002G018082E0AtanRatio) = N3.frac (79227570891) 1099511627776 := root129_rup_cert (79227570891 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G018082E0AtanUp = N3.frac (79227570891) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (79227570891 : Int) * 1099511627776 = (79227570891 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G018082E0AtanRatio) = q11EdgeS002G018082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G018082E0AtanH0 : Rat := ((1744542598798668014151911681929657737047420390875992040466171122891268154027461483212988279973454996531973482280818990457 : Rat) / (693 * 2 ^ 390))
def q11EdgeS002G018082E0AtanH1 : Rat := ((1921412258223266564764747003502526800092508213722303505472775605338386550005080080010513319805791 : Rat) / (693 * 2 ^ 312))
def q11EdgeS002G018082E0AtanH2 : Rat := ((19060972142625289655286494861871981658077264604726512732722543838264558637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G018082E0AtanH3 : Rat := ((9006677168553128057778850801930212312447527477839 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G018082E0AtanH4 : Rat := ((3310422735964687785809759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G018082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G018082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G018082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G018082E0AtanP1 : Rat := ((1569251997282493848025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G018082E0AtanP2 : Rat := ((2462551830975096079386694286021971796400625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G018082E0AtanP3 : Rat := ((3864364379169331722537604822978506578221984975761359400765015625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G018082E0AtanP4 : Rat := ((6064161520238798170389870947423202540162483897667214033541786868494570517705500390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G018082E0AtanP5 : Rat := ((9516197577478378268661643264870906848706183504634073948555985639549981960682126210238904527180796884765625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G018082E0AtanP6 : Rat := ((14933312054992774594646736364051035392146362111457815568853015700427117648577517071015870863339904585913732425066498906494140625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G018082E0AtanH6_exact : hsum (-q11EdgeS002G018082E0AtanDown ^ 2) 6 0 = q11EdgeS002G018082E0AtanH6 := by
  have hBridge1 : q11EdgeS002G018082E0AtanDown = N3.frac (39613785445) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39613785445 : Int) * (39613785445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1569251997282493848025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G018082E0AtanDown * q11EdgeS002G018082E0AtanDown) = N3.frac (1569251997282493848025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082E0AtanDown ^ 2) = (q11EdgeS002G018082E0AtanDown * q11EdgeS002G018082E0AtanDown) := pow_two q11EdgeS002G018082E0AtanDown
  have hBridge8 : (q11EdgeS002G018082E0AtanDown ^ 2) = N3.frac (1569251997282493848025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082E0AtanDown ^ 2)) = N3.frac (-1569251997282493848025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1569251997282493848025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G018082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G018082E0AtanH5_exact : hsum (-q11EdgeS002G018082E0AtanDown ^ 2) 5 1 = q11EdgeS002G018082E0AtanH5 := by
  have hBridge1 : q11EdgeS002G018082E0AtanDown = N3.frac (39613785445) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39613785445 : Int) * (39613785445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1569251997282493848025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G018082E0AtanDown * q11EdgeS002G018082E0AtanDown) = N3.frac (1569251997282493848025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082E0AtanDown ^ 2) = (q11EdgeS002G018082E0AtanDown * q11EdgeS002G018082E0AtanDown) := pow_two q11EdgeS002G018082E0AtanDown
  have hBridge8 : (q11EdgeS002G018082E0AtanDown ^ 2) = N3.frac (1569251997282493848025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082E0AtanDown ^ 2)) = N3.frac (-1569251997282493848025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1569251997282493848025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1569251997282493848025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G018082E0AtanDown ^ 2)) * q11EdgeS002G018082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G018082E0AtanDown ^ 2)) * q11EdgeS002G018082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G018082E0AtanDown ^ 2)) * q11EdgeS002G018082E0AtanH6)) = q11EdgeS002G018082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082E0AtanDown ^ 2) 5 0 q11EdgeS002G018082E0AtanH6 q11EdgeS002G018082E0AtanH5 q11EdgeS002G018082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a31b0ff7b6c29482 : q11EdgeS002G018082E0AtanH4 = N3.frac (3310422735964687785809759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G018082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082E0AtanH4_exact : hsum (-q11EdgeS002G018082E0AtanDown ^ 2) 4 2 = q11EdgeS002G018082E0AtanH4 := by
  have hBridge1 : q11EdgeS002G018082E0AtanDown = N3.frac (39613785445) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39613785445 : Int) * (39613785445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1569251997282493848025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G018082E0AtanDown * q11EdgeS002G018082E0AtanDown) = N3.frac (1569251997282493848025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082E0AtanDown ^ 2) = (q11EdgeS002G018082E0AtanDown * q11EdgeS002G018082E0AtanDown) := pow_two q11EdgeS002G018082E0AtanDown
  have hBridge8 : (q11EdgeS002G018082E0AtanDown ^ 2) = N3.frac (1569251997282493848025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082E0AtanDown ^ 2)) = N3.frac (-1569251997282493848025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1569251997282493848025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082E0AtanH4 = N3.frac (3310422735964687785809759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a31b0ff7b6c29482
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1569251997282493848025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1569251997282493848025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G018082E0AtanDown ^ 2)) * q11EdgeS002G018082E0AtanH5) = N3.frac (-1569251997282493848025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1569251997282493848025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3310422735964687785809759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G018082E0AtanDown ^ 2)) * q11EdgeS002G018082E0AtanH5)) = N3.frac (3310422735964687785809759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3310422735964687785809759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3310422735964687785809759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G018082E0AtanDown ^ 2)) * q11EdgeS002G018082E0AtanH5)) = q11EdgeS002G018082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082E0AtanDown ^ 2) 4 1 q11EdgeS002G018082E0AtanH5 q11EdgeS002G018082E0AtanH4 q11EdgeS002G018082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_53a67f3414514a67 : q11EdgeS002G018082E0AtanH3 = N3.frac (9006677168553128057778850801930212312447527477839) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G018082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082E0AtanH3_exact : hsum (-q11EdgeS002G018082E0AtanDown ^ 2) 3 3 = q11EdgeS002G018082E0AtanH3 := by
  have hBridge1 : q11EdgeS002G018082E0AtanDown = N3.frac (39613785445) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39613785445 : Int) * (39613785445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1569251997282493848025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G018082E0AtanDown * q11EdgeS002G018082E0AtanDown) = N3.frac (1569251997282493848025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082E0AtanDown ^ 2) = (q11EdgeS002G018082E0AtanDown * q11EdgeS002G018082E0AtanDown) := pow_two q11EdgeS002G018082E0AtanDown
  have hBridge8 : (q11EdgeS002G018082E0AtanDown ^ 2) = N3.frac (1569251997282493848025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082E0AtanDown ^ 2)) = N3.frac (-1569251997282493848025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1569251997282493848025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082E0AtanH3 = N3.frac (9006677168553128057778850801930212312447527477839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_53a67f3414514a67
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082E0AtanH4 = N3.frac (3310422735964687785809759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a31b0ff7b6c29482
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1569251997282493848025 : Int) * (3310422735964687785809759 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-5194887490261964086635585785969838810507875975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082E0AtanDown ^ 2)) * q11EdgeS002G018082E0AtanH4) = N3.frac (-5194887490261964086635585785969838810507875975) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-5194887490261964086635585785969838810507875975 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9006677168553128057778850801930212312447527477839 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G018082E0AtanDown ^ 2)) * q11EdgeS002G018082E0AtanH4)) = N3.frac (9006677168553128057778850801930212312447527477839) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9006677168553128057778850801930212312447527477839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9006677168553128057778850801930212312447527477839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G018082E0AtanDown ^ 2)) * q11EdgeS002G018082E0AtanH4)) = q11EdgeS002G018082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082E0AtanDown ^ 2) 3 2 q11EdgeS002G018082E0AtanH4 q11EdgeS002G018082E0AtanH3 q11EdgeS002G018082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6cf06ba631c3342d : q11EdgeS002G018082E0AtanH2 = N3.frac (19060972142625289655286494861871981658077264604726512732722543838264558637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G018082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082E0AtanH2_exact : hsum (-q11EdgeS002G018082E0AtanDown ^ 2) 2 4 = q11EdgeS002G018082E0AtanH2 := by
  have hBridge1 : q11EdgeS002G018082E0AtanDown = N3.frac (39613785445) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39613785445 : Int) * (39613785445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1569251997282493848025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G018082E0AtanDown * q11EdgeS002G018082E0AtanDown) = N3.frac (1569251997282493848025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082E0AtanDown ^ 2) = (q11EdgeS002G018082E0AtanDown * q11EdgeS002G018082E0AtanDown) := pow_two q11EdgeS002G018082E0AtanDown
  have hBridge8 : (q11EdgeS002G018082E0AtanDown ^ 2) = N3.frac (1569251997282493848025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082E0AtanDown ^ 2)) = N3.frac (-1569251997282493848025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1569251997282493848025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082E0AtanH2 = N3.frac (19060972142625289655286494861871981658077264604726512732722543838264558637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6cf06ba631c3342d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082E0AtanH3 = N3.frac (9006677168553128057778850801930212312447527477839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_53a67f3414514a67
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1569251997282493848025 : Int) * (9006677168553128057778850801930212312447527477839 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-14133746135630632696529677671986579223441893225959759637594662021417975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082E0AtanDown ^ 2)) * q11EdgeS002G018082E0AtanH3) = N3.frac (-14133746135630632696529677671986579223441893225959759637594662021417975) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-14133746135630632696529677671986579223441893225959759637594662021417975 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19060972142625289655286494861871981658077264604726512732722543838264558637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G018082E0AtanDown ^ 2)) * q11EdgeS002G018082E0AtanH3)) = N3.frac (19060972142625289655286494861871981658077264604726512732722543838264558637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19060972142625289655286494861871981658077264604726512732722543838264558637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19060972142625289655286494861871981658077264604726512732722543838264558637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G018082E0AtanDown ^ 2)) * q11EdgeS002G018082E0AtanH3)) = q11EdgeS002G018082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082E0AtanDown ^ 2) 2 3 q11EdgeS002G018082E0AtanH3 q11EdgeS002G018082E0AtanH2 q11EdgeS002G018082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_939acc1275bfeebb : q11EdgeS002G018082E0AtanH1 = N3.frac (1921412258223266564764747003502526800092508213722303505472775605338386550005080080010513319805791) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G018082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082E0AtanH1_exact : hsum (-q11EdgeS002G018082E0AtanDown ^ 2) 1 5 = q11EdgeS002G018082E0AtanH1 := by
  have hBridge1 : q11EdgeS002G018082E0AtanDown = N3.frac (39613785445) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39613785445 : Int) * (39613785445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1569251997282493848025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G018082E0AtanDown * q11EdgeS002G018082E0AtanDown) = N3.frac (1569251997282493848025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082E0AtanDown ^ 2) = (q11EdgeS002G018082E0AtanDown * q11EdgeS002G018082E0AtanDown) := pow_two q11EdgeS002G018082E0AtanDown
  have hBridge8 : (q11EdgeS002G018082E0AtanDown ^ 2) = N3.frac (1569251997282493848025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082E0AtanDown ^ 2)) = N3.frac (-1569251997282493848025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1569251997282493848025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082E0AtanH1 = N3.frac (1921412258223266564764747003502526800092508213722303505472775605338386550005080080010513319805791) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_939acc1275bfeebb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082E0AtanH2 = N3.frac (19060972142625289655286494861871981658077264604726512732722543838264558637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6cf06ba631c3342d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1569251997282493848025 : Int) * (19060972142625289655286494861871981658077264604726512732722543838264558637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-5982293720992142396385864173904990818525945122957392409125220469944530679794791299268875828385 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082E0AtanDown ^ 2)) * q11EdgeS002G018082E0AtanH2) = N3.frac (-5982293720992142396385864173904990818525945122957392409125220469944530679794791299268875828385) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-5982293720992142396385864173904990818525945122957392409125220469944530679794791299268875828385 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1921412258223266564764747003502526800092508213722303505472775605338386550005080080010513319805791 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G018082E0AtanDown ^ 2)) * q11EdgeS002G018082E0AtanH2)) = N3.frac (1921412258223266564764747003502526800092508213722303505472775605338386550005080080010513319805791) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1921412258223266564764747003502526800092508213722303505472775605338386550005080080010513319805791 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1921412258223266564764747003502526800092508213722303505472775605338386550005080080010513319805791 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G018082E0AtanDown ^ 2)) * q11EdgeS002G018082E0AtanH2)) = q11EdgeS002G018082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082E0AtanDown ^ 2) 1 4 q11EdgeS002G018082E0AtanH2 q11EdgeS002G018082E0AtanH1 q11EdgeS002G018082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_83eeb834d35df710 : q11EdgeS002G018082E0AtanH0 = N3.frac (1744542598798668014151911681929657737047420390875992040466171122891268154027461483212988279973454996531973482280818990457) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G018082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082E0AtanH0_exact : hsum (-q11EdgeS002G018082E0AtanDown ^ 2) 0 6 = q11EdgeS002G018082E0AtanH0 := by
  have hBridge1 : q11EdgeS002G018082E0AtanDown = N3.frac (39613785445) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39613785445 : Int) * (39613785445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1569251997282493848025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G018082E0AtanDown * q11EdgeS002G018082E0AtanDown) = N3.frac (1569251997282493848025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082E0AtanDown ^ 2) = (q11EdgeS002G018082E0AtanDown * q11EdgeS002G018082E0AtanDown) := pow_two q11EdgeS002G018082E0AtanDown
  have hBridge8 : (q11EdgeS002G018082E0AtanDown ^ 2) = N3.frac (1569251997282493848025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082E0AtanDown ^ 2)) = N3.frac (-1569251997282493848025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1569251997282493848025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082E0AtanH0 = N3.frac (1744542598798668014151911681929657737047420390875992040466171122891268154027461483212988279973454996531973482280818990457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_83eeb834d35df710
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082E0AtanH1 = N3.frac (1921412258223266564764747003502526800092508213722303505472775605338386550005080080010513319805791) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_939acc1275bfeebb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1569251997282493848025 : Int) * (1921412258223266564764747003502526800092508213722303505472775605338386550005080080010513319805791 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-3015180023819927871088304591911822435476205247691450150671586173838097981982801824457256963200781969082082345268912775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082E0AtanDown ^ 2)) * q11EdgeS002G018082E0AtanH1) = N3.frac (-3015180023819927871088304591911822435476205247691450150671586173838097981982801824457256963200781969082082345268912775) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-3015180023819927871088304591911822435476205247691450150671586173838097981982801824457256963200781969082082345268912775 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1744542598798668014151911681929657737047420390875992040466171122891268154027461483212988279973454996531973482280818990457 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G018082E0AtanDown ^ 2)) * q11EdgeS002G018082E0AtanH1)) = N3.frac (1744542598798668014151911681929657737047420390875992040466171122891268154027461483212988279973454996531973482280818990457) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1744542598798668014151911681929657737047420390875992040466171122891268154027461483212988279973454996531973482280818990457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1744542598798668014151911681929657737047420390875992040466171122891268154027461483212988279973454996531973482280818990457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G018082E0AtanDown ^ 2)) * q11EdgeS002G018082E0AtanH1)) = q11EdgeS002G018082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082E0AtanDown ^ 2) 0 5 q11EdgeS002G018082E0AtanH1 q11EdgeS002G018082E0AtanH0 q11EdgeS002G018082E0AtanH1_exact hBridge33
theorem q11EdgeS002G018082E0AtanP0_exact : (q11EdgeS002G018082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G018082E0AtanP0 := by
  have hBridge1 : q11EdgeS002G018082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G018082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_446ba7a3f3024fb6 : q11EdgeS002G018082E0AtanP1 = N3.frac (1569251997282493848025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G018082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082E0AtanP1_exact : (q11EdgeS002G018082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G018082E0AtanP1 := by
  have hBridge1 : q11EdgeS002G018082E0AtanP1 = N3.frac (1569251997282493848025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_446ba7a3f3024fb6
  have hBridge2 : q11EdgeS002G018082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G018082E0AtanDown = N3.frac (39613785445) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39613785445 : Int) * (39613785445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1569251997282493848025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G018082E0AtanDown * q11EdgeS002G018082E0AtanDown) = N3.frac (1569251997282493848025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082E0AtanDown ^ 2) = (q11EdgeS002G018082E0AtanDown * q11EdgeS002G018082E0AtanDown) := pow_two q11EdgeS002G018082E0AtanDown
  have hBridge10 : (q11EdgeS002G018082E0AtanDown ^ 2) = N3.frac (1569251997282493848025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1569251997282493848025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1569251997282493848025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082E0AtanP0 * (q11EdgeS002G018082E0AtanDown ^ 2)) = N3.frac (1569251997282493848025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1569251997282493848025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1569251997282493848025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082E0AtanP0 * (q11EdgeS002G018082E0AtanDown ^ 2)) = q11EdgeS002G018082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082E0AtanDown ^ 2) 0 q11EdgeS002G018082E0AtanP0 q11EdgeS002G018082E0AtanP1 q11EdgeS002G018082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1969c4ff3751c587 : q11EdgeS002G018082E0AtanP2 = N3.frac (2462551830975096079386694286021971796400625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G018082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082E0AtanP2_exact : (q11EdgeS002G018082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G018082E0AtanP2 := by
  have hBridge1 : q11EdgeS002G018082E0AtanP2 = N3.frac (2462551830975096079386694286021971796400625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1969c4ff3751c587
  have hBridge2 : q11EdgeS002G018082E0AtanP1 = N3.frac (1569251997282493848025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_446ba7a3f3024fb6
  have hBridge3 : q11EdgeS002G018082E0AtanDown = N3.frac (39613785445) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39613785445 : Int) * (39613785445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1569251997282493848025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G018082E0AtanDown * q11EdgeS002G018082E0AtanDown) = N3.frac (1569251997282493848025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082E0AtanDown ^ 2) = (q11EdgeS002G018082E0AtanDown * q11EdgeS002G018082E0AtanDown) := pow_two q11EdgeS002G018082E0AtanDown
  have hBridge10 : (q11EdgeS002G018082E0AtanDown ^ 2) = N3.frac (1569251997282493848025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1569251997282493848025 : Int) * (1569251997282493848025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (2462551830975096079386694286021971796400625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082E0AtanP1 * (q11EdgeS002G018082E0AtanDown ^ 2)) = N3.frac (2462551830975096079386694286021971796400625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2462551830975096079386694286021971796400625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (2462551830975096079386694286021971796400625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082E0AtanP1 * (q11EdgeS002G018082E0AtanDown ^ 2)) = q11EdgeS002G018082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082E0AtanDown ^ 2) 1 q11EdgeS002G018082E0AtanP1 q11EdgeS002G018082E0AtanP2 q11EdgeS002G018082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8bd061780e48abfa : q11EdgeS002G018082E0AtanP3 = N3.frac (3864364379169331722537604822978506578221984975761359400765015625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G018082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082E0AtanP3_exact : (q11EdgeS002G018082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G018082E0AtanP3 := by
  have hBridge1 : q11EdgeS002G018082E0AtanP3 = N3.frac (3864364379169331722537604822978506578221984975761359400765015625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8bd061780e48abfa
  have hBridge2 : q11EdgeS002G018082E0AtanP2 = N3.frac (2462551830975096079386694286021971796400625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1969c4ff3751c587
  have hBridge3 : q11EdgeS002G018082E0AtanDown = N3.frac (39613785445) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39613785445 : Int) * (39613785445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1569251997282493848025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G018082E0AtanDown * q11EdgeS002G018082E0AtanDown) = N3.frac (1569251997282493848025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082E0AtanDown ^ 2) = (q11EdgeS002G018082E0AtanDown * q11EdgeS002G018082E0AtanDown) := pow_two q11EdgeS002G018082E0AtanDown
  have hBridge10 : (q11EdgeS002G018082E0AtanDown ^ 2) = N3.frac (1569251997282493848025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2462551830975096079386694286021971796400625 : Int) * (1569251997282493848025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (3864364379169331722537604822978506578221984975761359400765015625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082E0AtanP2 * (q11EdgeS002G018082E0AtanDown ^ 2)) = N3.frac (3864364379169331722537604822978506578221984975761359400765015625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3864364379169331722537604822978506578221984975761359400765015625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (3864364379169331722537604822978506578221984975761359400765015625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082E0AtanP2 * (q11EdgeS002G018082E0AtanDown ^ 2)) = q11EdgeS002G018082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082E0AtanDown ^ 2) 2 q11EdgeS002G018082E0AtanP2 q11EdgeS002G018082E0AtanP3 q11EdgeS002G018082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_caceefcb6138f740 : q11EdgeS002G018082E0AtanP4 = N3.frac (6064161520238798170389870947423202540162483897667214033541786868494570517705500390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G018082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082E0AtanP4_exact : (q11EdgeS002G018082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G018082E0AtanP4 := by
  have hBridge1 : q11EdgeS002G018082E0AtanP4 = N3.frac (6064161520238798170389870947423202540162483897667214033541786868494570517705500390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_caceefcb6138f740
  have hBridge2 : q11EdgeS002G018082E0AtanP3 = N3.frac (3864364379169331722537604822978506578221984975761359400765015625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8bd061780e48abfa
  have hBridge3 : q11EdgeS002G018082E0AtanDown = N3.frac (39613785445) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39613785445 : Int) * (39613785445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1569251997282493848025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G018082E0AtanDown * q11EdgeS002G018082E0AtanDown) = N3.frac (1569251997282493848025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082E0AtanDown ^ 2) = (q11EdgeS002G018082E0AtanDown * q11EdgeS002G018082E0AtanDown) := pow_two q11EdgeS002G018082E0AtanDown
  have hBridge10 : (q11EdgeS002G018082E0AtanDown ^ 2) = N3.frac (1569251997282493848025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3864364379169331722537604822978506578221984975761359400765015625 : Int) * (1569251997282493848025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (6064161520238798170389870947423202540162483897667214033541786868494570517705500390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082E0AtanP3 * (q11EdgeS002G018082E0AtanDown ^ 2)) = N3.frac (6064161520238798170389870947423202540162483897667214033541786868494570517705500390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6064161520238798170389870947423202540162483897667214033541786868494570517705500390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (6064161520238798170389870947423202540162483897667214033541786868494570517705500390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082E0AtanP3 * (q11EdgeS002G018082E0AtanDown ^ 2)) = q11EdgeS002G018082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082E0AtanDown ^ 2) 3 q11EdgeS002G018082E0AtanP3 q11EdgeS002G018082E0AtanP4 q11EdgeS002G018082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1c04437591c842ea : q11EdgeS002G018082E0AtanP5 = N3.frac (9516197577478378268661643264870906848706183504634073948555985639549981960682126210238904527180796884765625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G018082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082E0AtanP5_exact : (q11EdgeS002G018082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G018082E0AtanP5 := by
  have hBridge1 : q11EdgeS002G018082E0AtanP5 = N3.frac (9516197577478378268661643264870906848706183504634073948555985639549981960682126210238904527180796884765625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1c04437591c842ea
  have hBridge2 : q11EdgeS002G018082E0AtanP4 = N3.frac (6064161520238798170389870947423202540162483897667214033541786868494570517705500390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_caceefcb6138f740
  have hBridge3 : q11EdgeS002G018082E0AtanDown = N3.frac (39613785445) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39613785445 : Int) * (39613785445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1569251997282493848025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G018082E0AtanDown * q11EdgeS002G018082E0AtanDown) = N3.frac (1569251997282493848025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082E0AtanDown ^ 2) = (q11EdgeS002G018082E0AtanDown * q11EdgeS002G018082E0AtanDown) := pow_two q11EdgeS002G018082E0AtanDown
  have hBridge10 : (q11EdgeS002G018082E0AtanDown ^ 2) = N3.frac (1569251997282493848025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6064161520238798170389870947423202540162483897667214033541786868494570517705500390625 : Int) * (1569251997282493848025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (9516197577478378268661643264870906848706183504634073948555985639549981960682126210238904527180796884765625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082E0AtanP4 * (q11EdgeS002G018082E0AtanDown ^ 2)) = N3.frac (9516197577478378268661643264870906848706183504634073948555985639549981960682126210238904527180796884765625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9516197577478378268661643264870906848706183504634073948555985639549981960682126210238904527180796884765625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (9516197577478378268661643264870906848706183504634073948555985639549981960682126210238904527180796884765625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082E0AtanP4 * (q11EdgeS002G018082E0AtanDown ^ 2)) = q11EdgeS002G018082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082E0AtanDown ^ 2) 4 q11EdgeS002G018082E0AtanP4 q11EdgeS002G018082E0AtanP5 q11EdgeS002G018082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_cb38fe4dd4a6be62 : q11EdgeS002G018082E0AtanP6 = N3.frac (14933312054992774594646736364051035392146362111457815568853015700427117648577517071015870863339904585913732425066498906494140625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G018082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082E0AtanP6_exact : (q11EdgeS002G018082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G018082E0AtanP6 := by
  have hBridge1 : q11EdgeS002G018082E0AtanP6 = N3.frac (14933312054992774594646736364051035392146362111457815568853015700427117648577517071015870863339904585913732425066498906494140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_cb38fe4dd4a6be62
  have hBridge2 : q11EdgeS002G018082E0AtanP5 = N3.frac (9516197577478378268661643264870906848706183504634073948555985639549981960682126210238904527180796884765625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1c04437591c842ea
  have hBridge3 : q11EdgeS002G018082E0AtanDown = N3.frac (39613785445) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39613785445 : Int) * (39613785445 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1569251997282493848025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G018082E0AtanDown * q11EdgeS002G018082E0AtanDown) = N3.frac (1569251997282493848025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082E0AtanDown ^ 2) = (q11EdgeS002G018082E0AtanDown * q11EdgeS002G018082E0AtanDown) := pow_two q11EdgeS002G018082E0AtanDown
  have hBridge10 : (q11EdgeS002G018082E0AtanDown ^ 2) = N3.frac (1569251997282493848025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9516197577478378268661643264870906848706183504634073948555985639549981960682126210238904527180796884765625 : Int) * (1569251997282493848025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (14933312054992774594646736364051035392146362111457815568853015700427117648577517071015870863339904585913732425066498906494140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082E0AtanP5 * (q11EdgeS002G018082E0AtanDown ^ 2)) = N3.frac (14933312054992774594646736364051035392146362111457815568853015700427117648577517071015870863339904585913732425066498906494140625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14933312054992774594646736364051035392146362111457815568853015700427117648577517071015870863339904585913732425066498906494140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (14933312054992774594646736364051035392146362111457815568853015700427117648577517071015870863339904585913732425066498906494140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082E0AtanP5 * (q11EdgeS002G018082E0AtanDown ^ 2)) = q11EdgeS002G018082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082E0AtanDown ^ 2) 5 q11EdgeS002G018082E0AtanP5 q11EdgeS002G018082E0AtanP6 q11EdgeS002G018082E0AtanP5_exact hBridge19
def q11EdgeS002G018082E0AtanSeries : QI := ⟨((20886592105675946153338382551122061570518031679651885922274116768530664957673047167849957548830712870492371851291889838891744531841609758724567666212022435 : Rat) / (693 * 2 ^ 507)), ((20886592105940092688281348178146504417425862405257630520033896499313454624748619368657406115967558647318342225939367472362281453766978217776282871499773789 : Rat) / (693 * 2 ^ 507))⟩
def q11EdgeS002G018082E0AtanShifted : QI := ⟨((20886592105675946153338382551122061570518031679651885922274116768530664957673047167849957548830712870492371851291889838891744531841609758724567666212022435 : Rat) / (693 * 2 ^ 507)), ((20886592105940092688281348178146504417425862405257630520033896499313454624748619368657406115967558647318342225939367472362281453766978217776282871499773789 : Rat) / (693 * 2 ^ 507))⟩
def q11EdgeS002G018082E0AtanPositive : QI := ⟨((41505269161434657824042558247622251125830126462336496221533787222180843950048238103391624180013164370356712477157582613345725868362431889997092674673728696703779803433267 : Rat) / (66089630126953125 * 2 ^ 507)), ((41505269161459848800795295276644328656604822871556497573248007727994805910126210666981239604028042360641422247932029353043191591788261195812381527642992006518901670475469 : Rat) / (66089630126953125 * 2 ^ 507))⟩
def q11EdgeS002G018082E0AtanValue : QI := ⟨((206002243999 : Rat) / 137438953472), ((824008975997 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_36710cf41112e995 : q11EdgeS002G018082E0AtanSeries.lo = N3.frac (20886592105675946153338382551122061570518031679651885922274116768530664957673047167849957548830712870492371851291889838891744531841609758724567666212022435) (((693 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G018082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_679b147d03b042ca : q11EdgeS002G018082E0AtanSeries.hi = N3.frac (20886592105940092688281348178146504417425862405257630520033896499313454624748619368657406115967558647318342225939367472362281453766978217776282871499773789) (((693 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G018082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082E0AtanSeries_exact : atser q11EdgeS002G018082E0AtanRatio = q11EdgeS002G018082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G018082E0AtanRatio q11EdgeS002G018082E0AtanDown q11EdgeS002G018082E0AtanUp q11EdgeS002G018082E0AtanH0 q11EdgeS002G018082E0AtanP6 q11EdgeS002G018082E0AtanSeries
    q11EdgeS002G018082E0AtanDown_exact q11EdgeS002G018082E0AtanUp_exact q11EdgeS002G018082E0AtanH0_exact q11EdgeS002G018082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082E0AtanDown = N3.frac (39613785445) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G018082E0AtanUp = N3.frac (79227570891) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G018082E0AtanH0 = N3.frac (1744542598798668014151911681929657737047420390875992040466171122891268154027461483212988279973454996531973482280818990457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_83eeb834d35df710
  have hBridge7 : q11EdgeS002G018082E0AtanP6 = N3.frac (14933312054992774594646736364051035392146362111457815568853015700427117648577517071015870863339904585913732425066498906494140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_cb38fe4dd4a6be62
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (39613785445 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39613785445 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G018082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (39613785445 : Int) * (1744542598798668014151911681929657737047420390875992040466171122891268154027461483212988279973454996531973482280818990457 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (69107936208473149464398053004550545177680739154879584292554660642869424717605071834000786960168036527980816609501872726845100498365 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G018082E0AtanDown * q11EdgeS002G018082E0AtanH0) = N3.frac (69107936208473149464398053004550545177680739154879584292554660642869424717605071834000786960168036527980816609501872726845100498365) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (39613785445 : Int) * (14933312054992774594646736364051035392146362111457815568853015700427117648577517071015870863339904585913732425066498906494140625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (591565019729715813817582659894997127054587426720567082112923988697936233390522670702047536570173896373158165565723827539186003868408203125 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G018082E0AtanDown * q11EdgeS002G018082E0AtanP6) = N3.frac (591565019729715813817582659894997127054587426720567082112923988697936233390522670702047536570173896373158165565723827539186003868408203125) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (591565019729715813817582659894997127054587426720567082112923988697936233390522670702047536570173896373158165565723827539186003868408203125 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (45505001517670447216737127684230548234968263593889775547147999130610479491578666977080579736167222797935243505055679041475846451416015625 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G018082E0AtanDown * q11EdgeS002G018082E0AtanP6) / (13 : Rat)) = N3.frac (45505001517670447216737127684230548234968263593889775547147999130610479491578666977080579736167222797935243505055679041475846451416015625) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : ((69107936208473149464398053004550545177680739154879584292554660642869424717605071834000786960168036527980816609501872726845100498365 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (45505001517670447216737127684230548234968263593889775547147999130610479491578666977080579736167222797935243505055679041475846451416015625 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((693 * 2 ^ 507 : Nat) : Int) : Int) = (20886592105675946153338382551122061570518031679651885922274116768530664957673047167849957548830712870492371851291889838891744531841609758724567666212022435 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G018082E0AtanDown * q11EdgeS002G018082E0AtanH0) - ((q11EdgeS002G018082E0AtanDown * q11EdgeS002G018082E0AtanP6) / (13 : Rat))) = N3.frac (20886592105675946153338382551122061570518031679651885922274116768530664957673047167849957548830712870492371851291889838891744531841609758724567666212022435) (((693 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt37 : ((69107936208473149464398053004550545177680739154879584292554660642869424717605071834000786960168036527980816609501872726845100498365 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (45505001517670447216737127684230548234968263593889775547147999130610479491578666977080579736167222797935243505055679041475846451416015625 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((693 * 2 ^ 507 : Nat) : Int) : Int) = (20886592105676009223270486042361903968177002023191739588287457899759573304799842193974532876863143104175886179062687777139242539012761244247749328809678685 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G018082E0AtanDown * q11EdgeS002G018082E0AtanH0) + ((q11EdgeS002G018082E0AtanDown * q11EdgeS002G018082E0AtanP6) / (13 : Rat))) = N3.frac (20886592105676009223270486042361903968177002023191739588287457899759573304799842193974532876863143104175886179062687777139242539012761244247749328809678685) (((693 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((79227570891 : Int) * 549755813888 - (39613785445 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G018082E0AtanUp - q11EdgeS002G018082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt47 : ((20886592105676009223270486042361903968177002023191739588287457899759573304799842193974532876863143104175886179062687777139242539012761244247749328809678685 : Int) * 1099511627776 + (1 : Int) * ((693 * 2 ^ 507 : Nat) : Int)) * (((693 * 2 ^ 507 : Nat) : Int) : Int) = (20886592105940092688281348178146504417425862405257630520033896499313454624748619368657406115967558647318342225939367472362281453766978217776282871499773789 : Int) * ((693 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G018082E0AtanDown * q11EdgeS002G018082E0AtanH0) + ((q11EdgeS002G018082E0AtanDown * q11EdgeS002G018082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G018082E0AtanUp - q11EdgeS002G018082E0AtanDown)) = N3.frac (20886592105940092688281348178146504417425862405257630520033896499313454624748619368657406115967558647318342225939367472362281453766978217776282871499773789) (((693 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G018082E0AtanSeries.lo = N3.frac (20886592105675946153338382551122061570518031679651885922274116768530664957673047167849957548830712870492371851291889838891744531841609758724567666212022435) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_36710cf41112e995
  have hBridge52 : q11EdgeS002G018082E0AtanSeries.hi = N3.frac (20886592105940092688281348178146504417425862405257630520033896499313454624748619368657406115967558647318342225939367472362281453766978217776282871499773789) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_679b147d03b042ca
  have hInt53 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt54 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt55 : (20886592105675946153338382551122061570518031679651885922274116768530664957673047167849957548830712870492371851291889838891744531841609758724567666212022435 : Int) * ((693 * 2 ^ 507 : Nat) : Int) = (20886592105675946153338382551122061570518031679651885922274116768530664957673047167849957548830712870492371851291889838891744531841609758724567666212022435 : Int) * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G018082E0AtanDown * q11EdgeS002G018082E0AtanH0) - ((q11EdgeS002G018082E0AtanDown * q11EdgeS002G018082E0AtanP6) / (13 : Rat))) = q11EdgeS002G018082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt58 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt59 : (20886592105940092688281348178146504417425862405257630520033896499313454624748619368657406115967558647318342225939367472362281453766978217776282871499773789 : Int) * ((693 * 2 ^ 507 : Nat) : Int) = (20886592105940092688281348178146504417425862405257630520033896499313454624748619368657406115967558647318342225939367472362281453766978217776282871499773789 : Int) * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G018082E0AtanDown * q11EdgeS002G018082E0AtanH0) + ((q11EdgeS002G018082E0AtanDown * q11EdgeS002G018082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G018082E0AtanUp - q11EdgeS002G018082E0AtanDown)) = q11EdgeS002G018082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c4f5215c38eaccac : q11EdgeS002G018082E0AtanShifted.lo = N3.frac (20886592105675946153338382551122061570518031679651885922274116768530664957673047167849957548830712870492371851291889838891744531841609758724567666212022435) (((693 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G018082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_db2079fd33ad35a9 : q11EdgeS002G018082E0AtanShifted.hi = N3.frac (20886592105940092688281348178146504417425862405257630520033896499313454624748619368657406115967558647318342225939367472362281453766978217776282871499773789) (((693 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G018082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082E0AtanShifted_exact : atanS q11EdgeS002G018082E0AtanReduced = q11EdgeS002G018082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G018082E0AtanReduced q11EdgeS002G018082E0AtanRatio q11EdgeS002G018082E0AtanIndex q11EdgeS002G018082E0AtanSeries q11EdgeS002G018082E0AtanShifted
    q11EdgeS002G018082E0AtanIndex_exact q11EdgeS002G018082E0AtanRatio_exact q11EdgeS002G018082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082E0AtanSeries.lo = N3.frac (20886592105675946153338382551122061570518031679651885922274116768530664957673047167849957548830712870492371851291889838891744531841609758724567666212022435) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_36710cf41112e995
  have hBridge5 : q11EdgeS002G018082E0AtanSeries.hi = N3.frac (20886592105940092688281348178146504417425862405257630520033896499313454624748619368657406115967558647318342225939367472362281453766978217776282871499773789) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_679b147d03b042ca
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt8 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt9 : ((0 : Int) * ((693 * 2 ^ 507 : Nat) : Int) + (20886592105675946153338382551122061570518031679651885922274116768530664957673047167849957548830712870492371851291889838891744531841609758724567666212022435 : Int) * 1) * (((693 * 2 ^ 507 : Nat) : Int) : Int) = (20886592105675946153338382551122061570518031679651885922274116768530664957673047167849957548830712870492371851291889838891744531841609758724567666212022435 : Int) * 1 * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G018082E0AtanSeries.lo) = N3.frac (20886592105675946153338382551122061570518031679651885922274116768530664957673047167849957548830712870492371851291889838891744531841609758724567666212022435) (((693 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt13 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : ((0 : Int) * ((693 * 2 ^ 507 : Nat) : Int) + (20886592105940092688281348178146504417425862405257630520033896499313454624748619368657406115967558647318342225939367472362281453766978217776282871499773789 : Int) * 1) * (((693 * 2 ^ 507 : Nat) : Int) : Int) = (20886592105940092688281348178146504417425862405257630520033896499313454624748619368657406115967558647318342225939367472362281453766978217776282871499773789 : Int) * 1 * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G018082E0AtanSeries.hi) = N3.frac (20886592105940092688281348178146504417425862405257630520033896499313454624748619368657406115967558647318342225939367472362281453766978217776282871499773789) (((693 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G018082E0AtanShifted.lo = N3.frac (20886592105675946153338382551122061570518031679651885922274116768530664957673047167849957548830712870492371851291889838891744531841609758724567666212022435) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c4f5215c38eaccac
  have hBridge17 : q11EdgeS002G018082E0AtanShifted.hi = N3.frac (20886592105940092688281348178146504417425862405257630520033896499313454624748619368657406115967558647318342225939367472362281453766978217776282871499773789) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_db2079fd33ad35a9
  have hInt18 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt19 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt20 : (20886592105675946153338382551122061570518031679651885922274116768530664957673047167849957548830712870492371851291889838891744531841609758724567666212022435 : Int) * ((693 * 2 ^ 507 : Nat) : Int) = (20886592105675946153338382551122061570518031679651885922274116768530664957673047167849957548830712870492371851291889838891744531841609758724567666212022435 : Int) * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G018082E0AtanSeries.lo) = q11EdgeS002G018082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt24 : (20886592105940092688281348178146504417425862405257630520033896499313454624748619368657406115967558647318342225939367472362281453766978217776282871499773789 : Int) * ((693 * 2 ^ 507 : Nat) : Int) = (20886592105940092688281348178146504417425862405257630520033896499313454624748619368657406115967558647318342225939367472362281453766978217776282871499773789 : Int) * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G018082E0AtanSeries.hi) = q11EdgeS002G018082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G018082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_da80cb1f29ddb23e : q11EdgeS002G018082E0AtanPositive.lo = N3.frac (41505269161434657824042558247622251125830126462336496221533787222180843950048238103391624180013164370356712477157582613345725868362431889997092674673728696703779803433267) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G018082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_958f11537db6ee33 : q11EdgeS002G018082E0AtanPositive.hi = N3.frac (41505269161459848800795295276644328656604822871556497573248007727994805910126210666981239604028042360641422247932029353043191591788261195812381527642992006518901670475469) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G018082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082E0AtanPositive_exact : atanP q11EdgeS002G018082E0AtanMagnitude = q11EdgeS002G018082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G018082E0AtanMagnitude q11EdgeS002G018082E0AtanReduced q11EdgeS002G018082E0AtanShifted q11EdgeS002G018082E0AtanPositive
    q11EdgeS002G018082E0AtanReduced_exact q11EdgeS002G018082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082E0AtanMagnitude = N3.frac (187932769399065476321) (13541882081250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13541882081250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13541882081249999999 rfl
  have hInt7 : (1 : Int) * 13541882081250000000 < (187932769399065476321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 174390887317815476320 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G018082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G018082E0AtanShifted.lo = N3.frac (20886592105675946153338382551122061570518031679651885922274116768530664957673047167849957548830712870492371851291889838891744531841609758724567666212022435) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c4f5215c38eaccac
  have hBridge24 : q11EdgeS002G018082E0AtanShifted.hi = N3.frac (20886592105940092688281348178146504417425862405257630520033896499313454624748619368657406115967558647318342225939367472362281453766978217776282871499773789) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_db2079fd33ad35a9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((693 * 2 ^ 507 : Nat) : Int) - (20886592105940092688281348178146504417425862405257630520033896499313454624748619368657406115967558647318342225939367472362281453766978217776282871499773789 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) = (41505269161434657824042558247622251125830126462336496221533787222180843950048238103391624180013164370356712477157582613345725868362431889997092674673728696703779803433267 : Int) * 100000000000000000000 * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G018082E0AtanShifted.hi) = N3.frac (41505269161434657824042558247622251125830126462336496221533787222180843950048238103391624180013164370356712477157582613345725868362431889997092674673728696703779803433267) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt42 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((693 * 2 ^ 507 : Nat) : Int) - (20886592105675946153338382551122061570518031679651885922274116768530664957673047167849957548830712870492371851291889838891744531841609758724567666212022435 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) = (41505269161459848800795295276644328656604822871556497573248007727994805910126210666981239604028042360641422247932029353043191591788261195812381527642992006518901670475469 : Int) * 200000000000000000000 * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G018082E0AtanShifted.lo) = N3.frac (41505269161459848800795295276644328656604822871556497573248007727994805910126210666981239604028042360641422247932029353043191591788261195812381527642992006518901670475469) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G018082E0AtanPositive.lo = N3.frac (41505269161434657824042558247622251125830126462336496221533787222180843950048238103391624180013164370356712477157582613345725868362431889997092674673728696703779803433267) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_da80cb1f29ddb23e
  have hBridge46 : q11EdgeS002G018082E0AtanPositive.hi = N3.frac (41505269161459848800795295276644328656604822871556497573248007727994805910126210666981239604028042360641422247932029353043191591788261195812381527642992006518901670475469) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_958f11537db6ee33
  have hInt47 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (41505269161434657824042558247622251125830126462336496221533787222180843950048238103391624180013164370356712477157582613345725868362431889997092674673728696703779803433267 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) = (41505269161434657824042558247622251125830126462336496221533787222180843950048238103391624180013164370356712477157582613345725868362431889997092674673728696703779803433267 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G018082E0AtanShifted.hi) = q11EdgeS002G018082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (41505269161459848800795295276644328656604822871556497573248007727994805910126210666981239604028042360641422247932029353043191591788261195812381527642992006518901670475469 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) = (41505269161459848800795295276644328656604822871556497573248007727994805910126210666981239604028042360641422247932029353043191591788261195812381527642992006518901670475469 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G018082E0AtanShifted.lo) = q11EdgeS002G018082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G018082E0AtanValue_exact : atanI q11EdgeS002G018082E0AtanArgument = q11EdgeS002G018082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G018082E0AtanArgument q11EdgeS002G018082E0AtanMagnitude q11EdgeS002G018082E0AtanPositive q11EdgeS002G018082E0AtanValue
    q11EdgeS002G018082E0AtanMagnitude_exact q11EdgeS002G018082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082E0AtanArgument = N3.frac (187932769399065476321) (13541882081250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13541882081250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13541882081249999999 rfl
  have hInt7 : (0 : Int) * 13541882081250000000 ≤ (187932769399065476321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187932769399065476321 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G018082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G018082E0AtanPositive.lo = N3.frac (41505269161434657824042558247622251125830126462336496221533787222180843950048238103391624180013164370356712477157582613345725868362431889997092674673728696703779803433267) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_da80cb1f29ddb23e
  have hBridge10 : q11EdgeS002G018082E0AtanPositive.hi = N3.frac (41505269161459848800795295276644328656604822871556497573248007727994805910126210666981239604028042360641422247932029353043191591788261195812381527642992006518901670475469) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_958f11537db6ee33
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1648017951992 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) ≤ (41505269161434657824042558247622251125830126462336496221533787222180843950048238103391624180013164370356712477157582613345725868362431889997092674673728696703779803433267 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5564853128920788891334016815153809257832586238600355118637644988602183898106482713124316069713088928709923669608992220562274716124850065301857972899137364784712559624192 rfl
  have hInt13 : (41505269161434657824042558247622251125830126462336496221533787222180843950048238103391624180013164370356712477157582613345725868362431889997092674673728696703779803433267 : Int) * 1099511627776 < ((1648017951992 : Int)+1) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 22126305211802188597913303252003493140679778726095004977943420906058713573920366243590847186901310252266205140210333087169507007340708740679058404291262635215287440375807 rfl
  have hBridge14 : (rdn q11EdgeS002G018082E0AtanPositive.lo) = N3.frac (1648017951992) 1099511627776 := root129_rdn_cert (1648017951992 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1648017951994 : Int)-1) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) < (41505269161459848800795295276644328656604822871556497573248007727994805910126210666981239604028042360641422247932029353043191591788261195812381527642992006518901670475469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5571466642867076845421316051357690073026121994127871336563965647016427700365358264844093153075443495677561770366362258729488232351640775183574266086779016168480067026943 rfl
  have hInt17 : (41505269161459848800795295276644328656604822871556497573248007727994805910126210666981239604028042360641422247932029353043191591788261195812381527642992006518901670475469 : Int) * 1099511627776 ≤ (1648017951994 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 22119691697855900643826004015799612325486242970567488760017100247644469771661490691871070103538955685298567039452963049002293491113918030797342111103620983831519932973056 rfl
  have hBridge18 : (rup q11EdgeS002G018082E0AtanPositive.hi) = N3.frac (1648017951994) 1099511627776 := root129_rup_cert (1648017951994 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G018082E0AtanValue.lo = N3.frac (206002243999) (137438953472) := rfl
  have hBridge20 : q11EdgeS002G018082E0AtanValue.hi = N3.frac (824008975997) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1648017951992 : Int) * 137438953472 = (206002243999 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G018082E0AtanPositive.lo) = q11EdgeS002G018082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1648017951994 : Int) * 549755813888 = (824008975997 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G018082E0AtanPositive.hi) = q11EdgeS002G018082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G018082E0 : EV := ⟨⟨((-45616739851 : Rat) / 1099511627776), ((-22808369761 : Rat) / 549755813888)⟩, ⟨((961688452827 : Rat) / 1099511627776), ((240422113241 : Rat) / 274877906944)⟩, ⟨((206002243999 : Rat) / 137438953472), ((824008975997 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G018082E0AtU_exact : edge q11EdgeS002G018082E0U q11EdgeS002G018082Y = q11EdgeS002G018082E0 := by
  refine q11Edge082_exact q11EdgeS002G018082E0U q11EdgeS002G018082Y q11EdgeS002G018082E0LogArgument q11EdgeS002G018082E0AtanArgument q11EdgeS002G018082E0LogValue q11EdgeS002G018082E0AtanValue q11EdgeS002G018082E0
    q11EdgeS002G018082E0LogArgument_exact q11EdgeS002G018082E0AtanArgument_exact q11EdgeS002G018082E0LogValue_exact q11EdgeS002G018082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082E0U = N3.frac (187932769399065476321) (78572607196634645000) := rfl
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
  have hInt18 : (0 : Int) * 78572607196634645000 ≤ (187932769399065476321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187932769399065476321 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G018082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15714521439326929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15714521439326928 rfl
  have hInt22 : (0 : Int) * 15714521439326929 ≤ (2708376416250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2708376416250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G018082E0LogValue.lo = N3.frac (961688452827) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G018082E0LogValue.hi = N3.frac (240422113241) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (961688452827 : Int) * (1099511627776 : Int) = (961688452827 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082E0LogValue.lo) = N3.frac (961688452827) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (240422113241 : Int) * (274877906944 : Int) = (240422113241 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082E0LogValue.hi) = N3.frac (240422113241) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G018082E0AtanValue.lo = N3.frac (206002243999) (137438953472) := rfl
  have hBridge37 : q11EdgeS002G018082E0AtanValue.hi = N3.frac (824008975997) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((961688452827 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-137823174949 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082E0LogValue.lo) - (1 : Rat)) = N3.frac (-137823174949) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (86391495237376010633105899520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (187932769399065476321 : Int) * (-137823174949 : Int) * (86391495237376010633105899520000 : Int) = (-25901490955537474740095199882629 : Int) * 78572607196634645000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G018082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082E0LogValue.lo) - (1 : Rat))) = N3.frac (-25901490955537474740095199882629) (86391495237376010633105899520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (134986711308400016614227968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2708376416250000 : Int) * (206002243999 : Int) * (134986711308400016614227968 : Int) = (34870726208841855536484375 : Int) * 15714521439326929 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS002G018082Y * q11EdgeS002G018082E0AtanValue.lo) = N3.frac (34870726208841855536484375) (134986711308400016614227968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (86391495237376010633105899520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (134986711308400016614227968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (86391495237376010633105899520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-25901490955537474740095199882629 : Int) * 134986711308400016614227968 + (34870726208841855536484375 : Int) * 86391495237376010633105899520000) * (86391495237376010633105899520000 : Int) = (-3584226181878687196745199882629 : Int) * 86391495237376010633105899520000 * 134986711308400016614227968 := rfl
  have hBridge57 : ((q11EdgeS002G018082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082E0AtanValue.lo)) = N3.frac (-3584226181878687196745199882629) (86391495237376010633105899520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((240422113241 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-34455793703 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082E0LogValue.hi) - (1 : Rat)) = N3.frac (-34455793703) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (21597873809344002658276474880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (187932769399065476321 : Int) * (-34455793703 : Int) * (21597873809344002658276474880000 : Int) = (-6475372732447671333105807406663 : Int) * 78572607196634645000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS002G018082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082E0LogValue.hi) - (1 : Rat))) = N3.frac (-6475372732447671333105807406663) (21597873809344002658276474880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (539946845233600066456911872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2708376416250000 : Int) * (824008975997 : Int) * (539946845233600066456911872 : Int) = (139482904835536695671953125 : Int) * 15714521439326929 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G018082Y * q11EdgeS002G018082E0AtanValue.hi) = N3.frac (139482904835536695671953125) (539946845233600066456911872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (21597873809344002658276474880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (539946845233600066456911872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (21597873809344002658276474880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-6475372732447671333105807406663 : Int) * 539946845233600066456911872 + (139482904835536695671953125 : Int) * 21597873809344002658276474880000) * (21597873809344002658276474880000 : Int) = (-896056539026203506227682406663 : Int) * 21597873809344002658276474880000 * 539946845233600066456911872 := rfl
  have hBridge77 : ((q11EdgeS002G018082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082E0AtanValue.hi)) = N3.frac (-896056539026203506227682406663) (21597873809344002658276474880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (86391495237376010633105899520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-45616739851 : Int) * 86391495237376010633105899520000 ≤ (-3584226181878687196745199882629 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27494175463356534473289835216896 rfl
  have hInt80 : (-3584226181878687196745199882629 : Int) * 1099511627776 < ((-45616739851 : Int)+1) * 86391495237376010633105899520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58897319774019476159816064303103 rfl
  have hBridge81 : (rdn ((q11EdgeS002G018082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082E0AtanValue.lo))) = N3.frac (-45616739851) 1099511627776 := root129_rdn_cert (-45616739851 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (21597873809344002658276474880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-45616739522 : Int)-1) * 21597873809344002658276474880000 < (-896056539026203506227682406663 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7439245714979898497620363968511 rfl
  have hInt84 : (-896056539026203506227682406663 : Int) * 1099511627776 ≤ (-45616739522 : Int) * 21597873809344002658276474880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14158628094364104160656110911488 rfl
  have hBridge85 : (rup ((q11EdgeS002G018082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082E0AtanValue.hi))) = N3.frac (-45616739522) 1099511627776 := root129_rup_cert (-45616739522 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G018082E0.g.lo = N3.frac (-45616739851) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-45616739851 : Int) * 1099511627776 = (-45616739851 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G018082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082E0AtanValue.lo))) = q11EdgeS002G018082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G018082E0.g.hi = N3.frac (-22808369761) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-45616739522 : Int) * 549755813888 = (-22808369761 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G018082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082E0AtanValue.hi))) = q11EdgeS002G018082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G018082E0.l.lo = N3.frac (961688452827) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (961688452827 : Int) * 1099511627776 = (961688452827 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082E0LogValue.lo) = q11EdgeS002G018082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G018082E0.l.hi = N3.frac (240422113241) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (240422113241 : Int) * 274877906944 = (240422113241 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082E0LogValue.hi) = q11EdgeS002G018082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G018082E0.a.lo = N3.frac (206002243999) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (206002243999 : Int) * 137438953472 = (206002243999 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS002G018082E0AtanValue.lo = q11EdgeS002G018082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G018082E0.a.hi = N3.frac (824008975997) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (824008975997 : Int) * 549755813888 = (824008975997 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G018082E0AtanValue.hi = q11EdgeS002G018082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G018082E0_exact : edge (q11EdgeS002G018082X) q11EdgeS002G018082Y = q11EdgeS002G018082E0 := by
  rw [q11EdgeS002G018082E0U_exact]
  exact q11EdgeS002G018082E0AtU_exact

end Li2Lean.P0.Q11Data
end
