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
def q11EdgeS002G018082F04U : Rat := ((541509501783921378821 : Rat) / 78572607196634645000)
def q11EdgeS002G018082F04LogArgument : Rat := ((293415923092573230783317647314617787350041 : Rat) / 6173654601676642407004213614276025000000)
def q11EdgeS002G018082F04AtanArgument : Rat := ((541509501783921378821 : Rat) / 13541882081250000000)
theorem q11EdgeS002G018082F04U_exact : q11EdgeS002G018082X + frequencyEdge 4 = q11EdgeS002G018082F04U := by
  have hBridge1 : q11EdgeS002G018082X = N3.frac (187932769399065476321) (78572607196634645000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187932769399065476321 : Int) * 2 + (9 : Int) * 78572607196634645000) * (78572607196634645000 : Int) = (541509501783921378821 : Int) * 78572607196634645000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G018082X + frequencyEdge 4) = N3.frac (541509501783921378821) (78572607196634645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G018082F04U = N3.frac (541509501783921378821) (78572607196634645000) := rfl
  have hInt9 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (541509501783921378821 : Int) * 78572607196634645000 = (541509501783921378821 : Int) * 78572607196634645000 := rfl
  have hBridge12 : (q11EdgeS002G018082X + frequencyEdge 4) = q11EdgeS002G018082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G018082F04LogArgument_exact : q11EdgeS002G018082F04U ^ 2 + q11EdgeS002G018082Y ^ 2 = q11EdgeS002G018082F04LogArgument := by
  have hBridge1 : q11EdgeS002G018082F04U = N3.frac (541509501783921378821) (78572607196634645000) := rfl
  have hInt2 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (541509501783921378821 : Int) * (541509501783921378821 : Int) * (6173654601676642407004213614276025000000 : Int) = (293232540522270750951716084814617787350041 : Int) * 78572607196634645000 * 78572607196634645000 := rfl
  have hBridge6 : (q11EdgeS002G018082F04U * q11EdgeS002G018082F04U) = N3.frac (293232540522270750951716084814617787350041) (6173654601676642407004213614276025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F04U ^ 2) = (q11EdgeS002G018082F04U * q11EdgeS002G018082F04U) := pow_two q11EdgeS002G018082F04U
  have hBridge8 : (q11EdgeS002G018082F04U ^ 2) = N3.frac (293232540522270750951716084814617787350041) (6173654601676642407004213614276025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((293232540522270750951716084814617787350041 : Int) * 246946184067065696280168544571041 + (7335302812099193264062500000000 : Int) * 6173654601676642407004213614276025000000) * (6173654601676642407004213614276025000000 : Int) = (293415923092573230783317647314617787350041 : Int) * 6173654601676642407004213614276025000000 * 246946184067065696280168544571041 := rfl
  have hBridge21 : ((q11EdgeS002G018082F04U ^ 2) + (q11EdgeS002G018082Y ^ 2)) = N3.frac (293415923092573230783317647314617787350041) (6173654601676642407004213614276025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G018082F04LogArgument = N3.frac (293415923092573230783317647314617787350041) (6173654601676642407004213614276025000000) := rfl
  have hInt23 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (293415923092573230783317647314617787350041 : Int) * 6173654601676642407004213614276025000000 = (293415923092573230783317647314617787350041 : Int) * 6173654601676642407004213614276025000000 := rfl
  have hBridge26 : ((q11EdgeS002G018082F04U ^ 2) + (q11EdgeS002G018082Y ^ 2)) = q11EdgeS002G018082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G018082F04AtanArgument_exact : q11EdgeS002G018082F04U / q11EdgeS002G018082Y = q11EdgeS002G018082F04AtanArgument := by
  have hBridge1 : q11EdgeS002G018082F04U = N3.frac (541509501783921378821) (78572607196634645000) := rfl
  have hBridge2 : q11EdgeS002G018082Y = N3.frac (2708376416250000) (15714521439326929) := rfl
  have hInt3 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13541882081250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2708376416250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (541509501783921378821 : Int) * 15714521439326929 * (13541882081250000000 : Int) = (541509501783921378821 : Int) * 78572607196634645000 * (2708376416250000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G018082F04U / q11EdgeS002G018082Y) = N3.frac (541509501783921378821) (13541882081250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G018082F04AtanArgument = N3.frac (541509501783921378821) (13541882081250000000) := rfl
  have hInt10 : (13541882081250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (13541882081250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (541509501783921378821 : Int) * 13541882081250000000 = (541509501783921378821 : Int) * 13541882081250000000 := rfl
  have hBridge13 : (q11EdgeS002G018082F04U / q11EdgeS002G018082Y) = q11EdgeS002G018082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G018082F04LogK : Int := 6
def q11EdgeS002G018082F04LogDown : Rat := ((816509426015 : Rat) / 1099511627776)
def q11EdgeS002G018082F04LogUp : Rat := ((25515919563 : Rat) / 34359738368)
def q11EdgeS002G018082F04LogY : Rat := ((-283002201761 : Rat) / 1916021053791)
theorem q11EdgeS002G018082F04LogK_exact : logRed q11EdgeS002G018082F04LogArgument = q11EdgeS002G018082F04LogK := by
  have hBridge1 : q11EdgeS002G018082F04LogArgument = N3.frac (293415923092573230783317647314617787350041) (6173654601676642407004213614276025000000) := rfl
  have hInt2 : (6173654601676642407004213614276025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1335146994629506255798067820565001747561 : Int) * 293415923092573230783317647314617787350041 + (-63455669804899520129131145708385298614409 : Int) * 6173654601676642407004213614276025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G018082F04LogArgument.num = (293415923092573230783317647314617787350041 : Int) ∧ q11EdgeS002G018082F04LogArgument.den = (6173654601676642407004213614276025000000 : Nat) := N3.canonical hInt2 (1335146994629506255798067820565001747561) (-63455669804899520129131145708385298614409) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 293415923092573230783317647314617787350041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (293415923092573230783317647314617787350041 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 293415923092573230783317647314617787350041 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6173654601676642407004213614276025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6173654601676642407004213614276025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6173654601676642407004213614276025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (197556947253652557024134835656832800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (293415923092573230783317647314617787350041 : Int) * 1 * (197556947253652557024134835656832800000000 : Int) = (293415923092573230783317647314617787350041 : Int) * 6173654601676642407004213614276025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G018082F04LogArgument / pow2z (5 : Int)) = N3.frac (293415923092573230783317647314617787350041) (197556947253652557024134835656832800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (197556947253652557024134835656832800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197556947253652557024134835656832799999999 rfl
  have hInt41 : (4 : Int) * 197556947253652557024134835656832800000000 < (293415923092573230783317647314617787350041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90019980263109464253413599316522162050122 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G018082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 132 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G018082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G018082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 293415923092573230783317647314617787350041 : Int) - (Nat.log2 6173654601676642407004213614276025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G018082F04LogArgument (5) he hBridge42
theorem q11EdgeS002G018082F04LogDown_exact : rdn (q11EdgeS002G018082F04LogArgument / pow2z q11EdgeS002G018082F04LogK) = q11EdgeS002G018082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G018082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G018082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G018082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082F04LogArgument = N3.frac (293415923092573230783317647314617787350041) (6173654601676642407004213614276025000000) := rfl
  have hInt10 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (395113894507305114048269671313665600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (293415923092573230783317647314617787350041 : Int) * 1 * (395113894507305114048269671313665600000000 : Int) = (293415923092573230783317647314617787350041 : Int) * 6173654601676642407004213614276025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082F04LogArgument / pow2z q11EdgeS002G018082F04LogK) = N3.frac (293415923092573230783317647314617787350041) (395113894507305114048269671313665600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (395113894507305114048269671313665600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (816509426015 : Int) * 395113894507305114048269671313665600000000 ≤ (293415923092573230783317647314617787350041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 201861019022115616308268486876417410338816 rfl
  have hInt18 : (293415923092573230783317647314617787350041 : Int) * 1099511627776 < ((816509426015 : Int)+1) * 395113894507305114048269671313665600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 193252875485189497740001184437248189661183 rfl
  have hBridge19 : (rdn (q11EdgeS002G018082F04LogArgument / pow2z q11EdgeS002G018082F04LogK)) = N3.frac (816509426015) 1099511627776 := root129_rdn_cert (816509426015 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G018082F04LogDown = N3.frac (816509426015) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (816509426015 : Int) * 1099511627776 = (816509426015 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G018082F04LogArgument / pow2z q11EdgeS002G018082F04LogK)) = q11EdgeS002G018082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G018082F04LogUp_exact : rup (q11EdgeS002G018082F04LogArgument / pow2z q11EdgeS002G018082F04LogK) = q11EdgeS002G018082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G018082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G018082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G018082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082F04LogArgument = N3.frac (293415923092573230783317647314617787350041) (6173654601676642407004213614276025000000) := rfl
  have hInt10 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (395113894507305114048269671313665600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (293415923092573230783317647314617787350041 : Int) * 1 * (395113894507305114048269671313665600000000 : Int) = (293415923092573230783317647314617787350041 : Int) * 6173654601676642407004213614276025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082F04LogArgument / pow2z q11EdgeS002G018082F04LogK) = N3.frac (293415923092573230783317647314617787350041) (395113894507305114048269671313665600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (395113894507305114048269671313665600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((816509426016 : Int)-1) * 395113894507305114048269671313665600000000 < (293415923092573230783317647314617787350041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201861019022115616308268486876417410338815 rfl
  have hInt18 : (293415923092573230783317647314617787350041 : Int) * 1099511627776 ≤ (816509426016 : Int) * 395113894507305114048269671313665600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 193252875485189497740001184437248189661184 rfl
  have hBridge19 : (rup (q11EdgeS002G018082F04LogArgument / pow2z q11EdgeS002G018082F04LogK)) = N3.frac (816509426016) 1099511627776 := root129_rup_cert (816509426016 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G018082F04LogUp = N3.frac (25515919563) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (816509426016 : Int) * 34359738368 = (25515919563 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G018082F04LogArgument / pow2z q11EdgeS002G018082F04LogK)) = q11EdgeS002G018082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G018082F04LogY_exact : logCoordinate q11EdgeS002G018082F04LogDown = q11EdgeS002G018082F04LogY := by
  have hBridge1 : q11EdgeS002G018082F04LogDown = N3.frac (816509426015) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((816509426015 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-283002201761 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G018082F04LogDown - (1 : Rat)) = N3.frac (-283002201761) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((816509426015 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1916021053791 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G018082F04LogDown + (1 : Rat)) = N3.frac (1916021053791) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1916021053791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1916021053791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-283002201761 : Int) * 1099511627776 * (1916021053791 : Int) = (-283002201761 : Int) * 1099511627776 * (1916021053791 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G018082F04LogDown - (1 : Rat)) / (q11EdgeS002G018082F04LogDown + (1 : Rat))) = N3.frac (-283002201761) (1916021053791) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G018082F04LogDown = ((q11EdgeS002G018082F04LogDown - (1 : Rat)) / (q11EdgeS002G018082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G018082F04LogDown = N3.frac (-283002201761) (1916021053791) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G018082F04LogY = N3.frac (-283002201761) (1916021053791) := rfl
  have hInt23 : (1916021053791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1916021053791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-283002201761 : Int) * 1916021053791 = (-283002201761 : Int) * 1916021053791 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G018082F04LogDown = q11EdgeS002G018082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G018082F04LogH0 : Rat := ((258613968818542136340392747898148345091700353405167050444316288028064096010398095749768118971521124530431897483913260131343372 : Rat) / 256722243094035257825830221695966235716418071545718131095085453337112356265727563828439356918093991842721274672042558008424385)
def q11EdgeS002G018082F04LogH1 : Rat := ((23619926448293358097557663893003540310840117721543066988573296894148169789609539645562598578470430347 : Rat) / 69929906067678434038260124063106078086622838760929891502137099861183843172106129094447045405949011585)
def q11EdgeS002G018082F04LogH2 : Rat := ((3870106208527585131614373157999261777617942699846935231306052961411542895712 : Rat) / 19048570562867401487813723198425897351265065973161925865713081211667473982785)
def q11EdgeS002G018082F04LogH3 : Rat := ((150810114385484672994141918897469849686661300707511 : Rat) / 1037747827481343313358494040603228463814477698363597)
def q11EdgeS002G018082F04LogH4 : Rat := ((4567035075565364337077620 : Rat) / 40382503464274115270188491)
def q11EdgeS002G018082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G018082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G018082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G018082F04LogP1 : Rat := ((80090246201573751501121 : Rat) / 3671136678570374115471681)
def q11EdgeS002G018082F04LogP2 : Rat := ((6414447536628698730367277625767680600864256641 : Rat) / 13477244512744718355305117410431538491097112965761)
def q11EdgeS002G018082F04LogP3 : Rat := ((513734682455670745740373996730009373317392291373291609338727543194561 : Rat) / 49476806656798445422892787528378954159130041488732274975878133017318114241)
def q11EdgeS002G018082F04LogP4 : Rat := ((41145137200161981340176686776832284731187465954675707698458859617937221364180668741512602881 : Rat) / 181636119656307620878597724839236566458760620158259458447109350288789203044431504141420897158309121)
def q11EdgeS002G018082F04LogP5 : Rat := ((3295324168358503986847141212635238792391713005885057833239836403711032641543120131447807523994324402912113699329601 : Rat) / 666811021023468202145013562846665547315371614404462678169053125550941185105785880073868459527516861929146167979331319502401)
def q11EdgeS002G018082F04LogP6 : Rat := ((263923323957828855526903608065909377401795152782825080382269270093184290148581539038568782259633870761849529396667699995921188025099982721 : Rat) / 2447954396954214961964306724610325698376031051428369827193849264305713999438196967538445142977336749020093431620884972157855053475501186864327006081)
theorem q11EdgeS002G018082F04LogH6_exact : hsum (q11EdgeS002G018082F04LogY ^ 2) 6 0 = q11EdgeS002G018082F04LogH6 := by
  have hBridge1 : q11EdgeS002G018082F04LogY = N3.frac (-283002201761) (1916021053791) := rfl
  have hInt2 : (1916021053791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916021053791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3671136678570374115471681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283002201761 : Int) * (-283002201761 : Int) * (3671136678570374115471681 : Int) = (80090246201573751501121 : Int) * 1916021053791 * 1916021053791 := rfl
  have hBridge6 : (q11EdgeS002G018082F04LogY * q11EdgeS002G018082F04LogY) = N3.frac (80090246201573751501121) (3671136678570374115471681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F04LogY ^ 2) = (q11EdgeS002G018082F04LogY * q11EdgeS002G018082F04LogY) := pow_two q11EdgeS002G018082F04LogY
  have hBridge8 : (q11EdgeS002G018082F04LogY ^ 2) = N3.frac (80090246201573751501121) (3671136678570374115471681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G018082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G018082F04LogH5_exact : hsum (q11EdgeS002G018082F04LogY ^ 2) 5 1 = q11EdgeS002G018082F04LogH5 := by
  have hBridge1 : q11EdgeS002G018082F04LogY = N3.frac (-283002201761) (1916021053791) := rfl
  have hInt2 : (1916021053791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916021053791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3671136678570374115471681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283002201761 : Int) * (-283002201761 : Int) * (3671136678570374115471681 : Int) = (80090246201573751501121 : Int) * 1916021053791 * 1916021053791 := rfl
  have hBridge6 : (q11EdgeS002G018082F04LogY * q11EdgeS002G018082F04LogY) = N3.frac (80090246201573751501121) (3671136678570374115471681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F04LogY ^ 2) = (q11EdgeS002G018082F04LogY * q11EdgeS002G018082F04LogY) := pow_two q11EdgeS002G018082F04LogY
  have hBridge8 : (q11EdgeS002G018082F04LogY ^ 2) = N3.frac (80090246201573751501121) (3671136678570374115471681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3671136678570374115471681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80090246201573751501121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3671136678570374115471681 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G018082F04LogY ^ 2) * q11EdgeS002G018082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G018082F04LogY ^ 2) * q11EdgeS002G018082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G018082F04LogY ^ 2) * q11EdgeS002G018082F04LogH6)) = q11EdgeS002G018082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082F04LogY ^ 2) 5 0 q11EdgeS002G018082F04LogH6 q11EdgeS002G018082F04LogH5 q11EdgeS002G018082F04LogH6_exact hBridge32
theorem q11EdgeS002G018082F04LogH4_exact : hsum (q11EdgeS002G018082F04LogY ^ 2) 4 2 = q11EdgeS002G018082F04LogH4 := by
  have hBridge1 : q11EdgeS002G018082F04LogY = N3.frac (-283002201761) (1916021053791) := rfl
  have hInt2 : (1916021053791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916021053791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3671136678570374115471681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283002201761 : Int) * (-283002201761 : Int) * (3671136678570374115471681 : Int) = (80090246201573751501121 : Int) * 1916021053791 * 1916021053791 := rfl
  have hBridge6 : (q11EdgeS002G018082F04LogY * q11EdgeS002G018082F04LogY) = N3.frac (80090246201573751501121) (3671136678570374115471681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F04LogY ^ 2) = (q11EdgeS002G018082F04LogY * q11EdgeS002G018082F04LogY) := pow_two q11EdgeS002G018082F04LogY
  have hBridge8 : (q11EdgeS002G018082F04LogY ^ 2) = N3.frac (80090246201573751501121) (3671136678570374115471681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082F04LogH4 = N3.frac (4567035075565364337077620) (40382503464274115270188491) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3671136678570374115471681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40382503464274115270188491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80090246201573751501121 : Int) * (1 : Int) * (40382503464274115270188491 : Int) = (80090246201573751501121 : Int) * 3671136678570374115471681 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G018082F04LogY ^ 2) * q11EdgeS002G018082F04LogH5) = N3.frac (80090246201573751501121) (40382503464274115270188491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40382503464274115270188491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40382503464274115270188491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40382503464274115270188491 + (80090246201573751501121 : Int) * 9) * (40382503464274115270188491 : Int) = (4567035075565364337077620 : Int) * 9 * 40382503464274115270188491 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G018082F04LogY ^ 2) * q11EdgeS002G018082F04LogH5)) = N3.frac (4567035075565364337077620) (40382503464274115270188491) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40382503464274115270188491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40382503464274115270188491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4567035075565364337077620 : Int) * 40382503464274115270188491 = (4567035075565364337077620 : Int) * 40382503464274115270188491 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G018082F04LogY ^ 2) * q11EdgeS002G018082F04LogH5)) = q11EdgeS002G018082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082F04LogY ^ 2) 4 1 q11EdgeS002G018082F04LogH5 q11EdgeS002G018082F04LogH4 q11EdgeS002G018082F04LogH5_exact hBridge32
theorem q11EdgeS002G018082F04LogH3_exact : hsum (q11EdgeS002G018082F04LogY ^ 2) 3 3 = q11EdgeS002G018082F04LogH3 := by
  have hBridge1 : q11EdgeS002G018082F04LogY = N3.frac (-283002201761) (1916021053791) := rfl
  have hInt2 : (1916021053791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916021053791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3671136678570374115471681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283002201761 : Int) * (-283002201761 : Int) * (3671136678570374115471681 : Int) = (80090246201573751501121 : Int) * 1916021053791 * 1916021053791 := rfl
  have hBridge6 : (q11EdgeS002G018082F04LogY * q11EdgeS002G018082F04LogY) = N3.frac (80090246201573751501121) (3671136678570374115471681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F04LogY ^ 2) = (q11EdgeS002G018082F04LogY * q11EdgeS002G018082F04LogY) := pow_two q11EdgeS002G018082F04LogY
  have hBridge8 : (q11EdgeS002G018082F04LogY ^ 2) = N3.frac (80090246201573751501121) (3671136678570374115471681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082F04LogH3 = N3.frac (150810114385484672994141918897469849686661300707511) (1037747827481343313358494040603228463814477698363597) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082F04LogH4 = N3.frac (4567035075565364337077620) (40382503464274115270188491) := rfl
  have hInt19 : (3671136678570374115471681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40382503464274115270188491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (148249689640191901908356291514746923402068242623371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80090246201573751501121 : Int) * (4567035075565364337077620 : Int) * (148249689640191901908356291514746923402068242623371 : Int) = (365774963613253012255089626103275183513294012020 : Int) * 3671136678570374115471681 * 40382503464274115270188491 := rfl
  have hBridge23 : ((q11EdgeS002G018082F04LogY ^ 2) * q11EdgeS002G018082F04LogH4) = N3.frac (365774963613253012255089626103275183513294012020) (148249689640191901908356291514746923402068242623371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (148249689640191901908356291514746923402068242623371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1037747827481343313358494040603228463814477698363597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 148249689640191901908356291514746923402068242623371 + (365774963613253012255089626103275183513294012020 : Int) * 7) * (1037747827481343313358494040603228463814477698363597 : Int) = (150810114385484672994141918897469849686661300707511 : Int) * 7 * 148249689640191901908356291514746923402068242623371 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G018082F04LogY ^ 2) * q11EdgeS002G018082F04LogH4)) = N3.frac (150810114385484672994141918897469849686661300707511) (1037747827481343313358494040603228463814477698363597) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1037747827481343313358494040603228463814477698363597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1037747827481343313358494040603228463814477698363597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (150810114385484672994141918897469849686661300707511 : Int) * 1037747827481343313358494040603228463814477698363597 = (150810114385484672994141918897469849686661300707511 : Int) * 1037747827481343313358494040603228463814477698363597 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G018082F04LogY ^ 2) * q11EdgeS002G018082F04LogH4)) = q11EdgeS002G018082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082F04LogY ^ 2) 3 2 q11EdgeS002G018082F04LogH4 q11EdgeS002G018082F04LogH3 q11EdgeS002G018082F04LogH4_exact hBridge32
theorem q11EdgeS002G018082F04LogH2_exact : hsum (q11EdgeS002G018082F04LogY ^ 2) 2 4 = q11EdgeS002G018082F04LogH2 := by
  have hBridge1 : q11EdgeS002G018082F04LogY = N3.frac (-283002201761) (1916021053791) := rfl
  have hInt2 : (1916021053791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916021053791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3671136678570374115471681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283002201761 : Int) * (-283002201761 : Int) * (3671136678570374115471681 : Int) = (80090246201573751501121 : Int) * 1916021053791 * 1916021053791 := rfl
  have hBridge6 : (q11EdgeS002G018082F04LogY * q11EdgeS002G018082F04LogY) = N3.frac (80090246201573751501121) (3671136678570374115471681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F04LogY ^ 2) = (q11EdgeS002G018082F04LogY * q11EdgeS002G018082F04LogY) := pow_two q11EdgeS002G018082F04LogY
  have hBridge8 : (q11EdgeS002G018082F04LogY ^ 2) = N3.frac (80090246201573751501121) (3671136678570374115471681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082F04LogH2 = N3.frac (3870106208527585131614373157999261777617942699846935231306052961411542895712) (19048570562867401487813723198425897351265065973161925865713081211667473982785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082F04LogH3 = N3.frac (150810114385484672994141918897469849686661300707511) (1037747827481343313358494040603228463814477698363597) := rfl
  have hInt19 : (3671136678570374115471681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1037747827481343313358494040603228463814477698363597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3809714112573480297562744639685179470253013194632385173142616242333494796557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80090246201573751501121 : Int) * (150810114385484672994141918897469849686661300707511 : Int) * (3809714112573480297562744639685179470253013194632385173142616242333494796557 : Int) = (12078419190820966810325703662816461472985901042910011632687343815609619831 : Int) * 3671136678570374115471681 * 1037747827481343313358494040603228463814477698363597 := rfl
  have hBridge23 : ((q11EdgeS002G018082F04LogY ^ 2) * q11EdgeS002G018082F04LogH3) = N3.frac (12078419190820966810325703662816461472985901042910011632687343815609619831) (3809714112573480297562744639685179470253013194632385173142616242333494796557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3809714112573480297562744639685179470253013194632385173142616242333494796557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19048570562867401487813723198425897351265065973161925865713081211667473982785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3809714112573480297562744639685179470253013194632385173142616242333494796557 + (12078419190820966810325703662816461472985901042910011632687343815609619831 : Int) * 5) * (19048570562867401487813723198425897351265065973161925865713081211667473982785 : Int) = (3870106208527585131614373157999261777617942699846935231306052961411542895712 : Int) * 5 * 3809714112573480297562744639685179470253013194632385173142616242333494796557 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G018082F04LogY ^ 2) * q11EdgeS002G018082F04LogH3)) = N3.frac (3870106208527585131614373157999261777617942699846935231306052961411542895712) (19048570562867401487813723198425897351265065973161925865713081211667473982785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19048570562867401487813723198425897351265065973161925865713081211667473982785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19048570562867401487813723198425897351265065973161925865713081211667473982785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3870106208527585131614373157999261777617942699846935231306052961411542895712 : Int) * 19048570562867401487813723198425897351265065973161925865713081211667473982785 = (3870106208527585131614373157999261777617942699846935231306052961411542895712 : Int) * 19048570562867401487813723198425897351265065973161925865713081211667473982785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G018082F04LogY ^ 2) * q11EdgeS002G018082F04LogH3)) = q11EdgeS002G018082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082F04LogY ^ 2) 2 3 q11EdgeS002G018082F04LogH3 q11EdgeS002G018082F04LogH2 q11EdgeS002G018082F04LogH3_exact hBridge32
theorem q11EdgeS002G018082F04LogH1_exact : hsum (q11EdgeS002G018082F04LogY ^ 2) 1 5 = q11EdgeS002G018082F04LogH1 := by
  have hBridge1 : q11EdgeS002G018082F04LogY = N3.frac (-283002201761) (1916021053791) := rfl
  have hInt2 : (1916021053791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916021053791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3671136678570374115471681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283002201761 : Int) * (-283002201761 : Int) * (3671136678570374115471681 : Int) = (80090246201573751501121 : Int) * 1916021053791 * 1916021053791 := rfl
  have hBridge6 : (q11EdgeS002G018082F04LogY * q11EdgeS002G018082F04LogY) = N3.frac (80090246201573751501121) (3671136678570374115471681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F04LogY ^ 2) = (q11EdgeS002G018082F04LogY * q11EdgeS002G018082F04LogY) := pow_two q11EdgeS002G018082F04LogY
  have hBridge8 : (q11EdgeS002G018082F04LogY ^ 2) = N3.frac (80090246201573751501121) (3671136678570374115471681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082F04LogH1 = N3.frac (23619926448293358097557663893003540310840117721543066988573296894148169789609539645562598578470430347) (69929906067678434038260124063106078086622838760929891502137099861183843172106129094447045405949011585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082F04LogH2 = N3.frac (3870106208527585131614373157999261777617942699846935231306052961411542895712) (19048570562867401487813723198425897351265065973161925865713081211667473982785) := rfl
  have hInt19 : (3671136678570374115471681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19048570562867401487813723198425897351265065973161925865713081211667473982785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69929906067678434038260124063106078086622838760929891502137099861183843172106129094447045405949011585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80090246201573751501121 : Int) * (3870106208527585131614373157999261777617942699846935231306052961411542895712 : Int) * (69929906067678434038260124063106078086622838760929891502137099861183843172106129094447045405949011585 : Int) = (309957759067213418137622538634847615299171467899769821194263607086888732240829947413583443154093152 : Int) * 3671136678570374115471681 * 19048570562867401487813723198425897351265065973161925865713081211667473982785 := rfl
  have hBridge23 : ((q11EdgeS002G018082F04LogY ^ 2) * q11EdgeS002G018082F04LogH2) = N3.frac (309957759067213418137622538634847615299171467899769821194263607086888732240829947413583443154093152) (69929906067678434038260124063106078086622838760929891502137099861183843172106129094447045405949011585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69929906067678434038260124063106078086622838760929891502137099861183843172106129094447045405949011585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (69929906067678434038260124063106078086622838760929891502137099861183843172106129094447045405949011585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 69929906067678434038260124063106078086622838760929891502137099861183843172106129094447045405949011585 + (309957759067213418137622538634847615299171467899769821194263607086888732240829947413583443154093152 : Int) * 3) * (69929906067678434038260124063106078086622838760929891502137099861183843172106129094447045405949011585 : Int) = (23619926448293358097557663893003540310840117721543066988573296894148169789609539645562598578470430347 : Int) * 3 * 69929906067678434038260124063106078086622838760929891502137099861183843172106129094447045405949011585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G018082F04LogY ^ 2) * q11EdgeS002G018082F04LogH2)) = N3.frac (23619926448293358097557663893003540310840117721543066988573296894148169789609539645562598578470430347) (69929906067678434038260124063106078086622838760929891502137099861183843172106129094447045405949011585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (69929906067678434038260124063106078086622838760929891502137099861183843172106129094447045405949011585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (69929906067678434038260124063106078086622838760929891502137099861183843172106129094447045405949011585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23619926448293358097557663893003540310840117721543066988573296894148169789609539645562598578470430347 : Int) * 69929906067678434038260124063106078086622838760929891502137099861183843172106129094447045405949011585 = (23619926448293358097557663893003540310840117721543066988573296894148169789609539645562598578470430347 : Int) * 69929906067678434038260124063106078086622838760929891502137099861183843172106129094447045405949011585 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G018082F04LogY ^ 2) * q11EdgeS002G018082F04LogH2)) = q11EdgeS002G018082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082F04LogY ^ 2) 1 4 q11EdgeS002G018082F04LogH2 q11EdgeS002G018082F04LogH1 q11EdgeS002G018082F04LogH2_exact hBridge32
theorem q11EdgeS002G018082F04LogH0_exact : hsum (q11EdgeS002G018082F04LogY ^ 2) 0 6 = q11EdgeS002G018082F04LogH0 := by
  have hBridge1 : q11EdgeS002G018082F04LogY = N3.frac (-283002201761) (1916021053791) := rfl
  have hInt2 : (1916021053791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916021053791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3671136678570374115471681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-283002201761 : Int) * (-283002201761 : Int) * (3671136678570374115471681 : Int) = (80090246201573751501121 : Int) * 1916021053791 * 1916021053791 := rfl
  have hBridge6 : (q11EdgeS002G018082F04LogY * q11EdgeS002G018082F04LogY) = N3.frac (80090246201573751501121) (3671136678570374115471681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F04LogY ^ 2) = (q11EdgeS002G018082F04LogY * q11EdgeS002G018082F04LogY) := pow_two q11EdgeS002G018082F04LogY
  have hBridge8 : (q11EdgeS002G018082F04LogY ^ 2) = N3.frac (80090246201573751501121) (3671136678570374115471681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082F04LogH0 = N3.frac (258613968818542136340392747898148345091700353405167050444316288028064096010398095749768118971521124530431897483913260131343372) (256722243094035257825830221695966235716418071545718131095085453337112356265727563828439356918093991842721274672042558008424385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082F04LogH1 = N3.frac (23619926448293358097557663893003540310840117721543066988573296894148169789609539645562598578470430347) (69929906067678434038260124063106078086622838760929891502137099861183843172106129094447045405949011585) := rfl
  have hInt19 : (3671136678570374115471681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (69929906067678434038260124063106078086622838760929891502137099861183843172106129094447045405949011585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (256722243094035257825830221695966235716418071545718131095085453337112356265727563828439356918093991842721274672042558008424385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (80090246201573751501121 : Int) * (23619926448293358097557663893003540310840117721543066988573296894148169789609539645562598578470430347 : Int) * (256722243094035257825830221695966235716418071545718131095085453337112356265727563828439356918093991842721274672042558008424385 : Int) = (1891725724506878514562526202182109375282281859448919349230834690951739744670531921328762053427132687710622811870702122918987 : Int) * 3671136678570374115471681 * 69929906067678434038260124063106078086622838760929891502137099861183843172106129094447045405949011585 := rfl
  have hBridge23 : ((q11EdgeS002G018082F04LogY ^ 2) * q11EdgeS002G018082F04LogH1) = N3.frac (1891725724506878514562526202182109375282281859448919349230834690951739744670531921328762053427132687710622811870702122918987) (256722243094035257825830221695966235716418071545718131095085453337112356265727563828439356918093991842721274672042558008424385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (256722243094035257825830221695966235716418071545718131095085453337112356265727563828439356918093991842721274672042558008424385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (256722243094035257825830221695966235716418071545718131095085453337112356265727563828439356918093991842721274672042558008424385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 256722243094035257825830221695966235716418071545718131095085453337112356265727563828439356918093991842721274672042558008424385 + (1891725724506878514562526202182109375282281859448919349230834690951739744670531921328762053427132687710622811870702122918987 : Int) * 1) * (256722243094035257825830221695966235716418071545718131095085453337112356265727563828439356918093991842721274672042558008424385 : Int) = (258613968818542136340392747898148345091700353405167050444316288028064096010398095749768118971521124530431897483913260131343372 : Int) * 1 * 256722243094035257825830221695966235716418071545718131095085453337112356265727563828439356918093991842721274672042558008424385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G018082F04LogY ^ 2) * q11EdgeS002G018082F04LogH1)) = N3.frac (258613968818542136340392747898148345091700353405167050444316288028064096010398095749768118971521124530431897483913260131343372) (256722243094035257825830221695966235716418071545718131095085453337112356265727563828439356918093991842721274672042558008424385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (256722243094035257825830221695966235716418071545718131095085453337112356265727563828439356918093991842721274672042558008424385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (256722243094035257825830221695966235716418071545718131095085453337112356265727563828439356918093991842721274672042558008424385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (258613968818542136340392747898148345091700353405167050444316288028064096010398095749768118971521124530431897483913260131343372 : Int) * 256722243094035257825830221695966235716418071545718131095085453337112356265727563828439356918093991842721274672042558008424385 = (258613968818542136340392747898148345091700353405167050444316288028064096010398095749768118971521124530431897483913260131343372 : Int) * 256722243094035257825830221695966235716418071545718131095085453337112356265727563828439356918093991842721274672042558008424385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G018082F04LogY ^ 2) * q11EdgeS002G018082F04LogH1)) = q11EdgeS002G018082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082F04LogY ^ 2) 0 5 q11EdgeS002G018082F04LogH1 q11EdgeS002G018082F04LogH0 q11EdgeS002G018082F04LogH1_exact hBridge32
theorem q11EdgeS002G018082F04LogP0_exact : (q11EdgeS002G018082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G018082F04LogP0 := by
  have hBridge1 : q11EdgeS002G018082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G018082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G018082F04LogP1_exact : (q11EdgeS002G018082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G018082F04LogP1 := by
  have hBridge1 : q11EdgeS002G018082F04LogP1 = N3.frac (80090246201573751501121) (3671136678570374115471681) := rfl
  have hBridge2 : q11EdgeS002G018082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G018082F04LogY = N3.frac (-283002201761) (1916021053791) := rfl
  have hInt4 : (1916021053791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916021053791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3671136678570374115471681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283002201761 : Int) * (-283002201761 : Int) * (3671136678570374115471681 : Int) = (80090246201573751501121 : Int) * 1916021053791 * 1916021053791 := rfl
  have hBridge8 : (q11EdgeS002G018082F04LogY * q11EdgeS002G018082F04LogY) = N3.frac (80090246201573751501121) (3671136678570374115471681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082F04LogY ^ 2) = (q11EdgeS002G018082F04LogY * q11EdgeS002G018082F04LogY) := pow_two q11EdgeS002G018082F04LogY
  have hBridge10 : (q11EdgeS002G018082F04LogY ^ 2) = N3.frac (80090246201573751501121) (3671136678570374115471681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3671136678570374115471681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3671136678570374115471681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (80090246201573751501121 : Int) * (3671136678570374115471681 : Int) = (80090246201573751501121 : Int) * 1 * 3671136678570374115471681 := rfl
  have hBridge15 : (q11EdgeS002G018082F04LogP0 * (q11EdgeS002G018082F04LogY ^ 2)) = N3.frac (80090246201573751501121) (3671136678570374115471681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3671136678570374115471681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3671136678570374115471681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (80090246201573751501121 : Int) * 3671136678570374115471681 = (80090246201573751501121 : Int) * 3671136678570374115471681 := rfl
  have hBridge19 : (q11EdgeS002G018082F04LogP0 * (q11EdgeS002G018082F04LogY ^ 2)) = q11EdgeS002G018082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082F04LogY ^ 2) 0 q11EdgeS002G018082F04LogP0 q11EdgeS002G018082F04LogP1 q11EdgeS002G018082F04LogP0_exact hBridge19
theorem q11EdgeS002G018082F04LogP2_exact : (q11EdgeS002G018082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G018082F04LogP2 := by
  have hBridge1 : q11EdgeS002G018082F04LogP2 = N3.frac (6414447536628698730367277625767680600864256641) (13477244512744718355305117410431538491097112965761) := rfl
  have hBridge2 : q11EdgeS002G018082F04LogP1 = N3.frac (80090246201573751501121) (3671136678570374115471681) := rfl
  have hBridge3 : q11EdgeS002G018082F04LogY = N3.frac (-283002201761) (1916021053791) := rfl
  have hInt4 : (1916021053791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916021053791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3671136678570374115471681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283002201761 : Int) * (-283002201761 : Int) * (3671136678570374115471681 : Int) = (80090246201573751501121 : Int) * 1916021053791 * 1916021053791 := rfl
  have hBridge8 : (q11EdgeS002G018082F04LogY * q11EdgeS002G018082F04LogY) = N3.frac (80090246201573751501121) (3671136678570374115471681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082F04LogY ^ 2) = (q11EdgeS002G018082F04LogY * q11EdgeS002G018082F04LogY) := pow_two q11EdgeS002G018082F04LogY
  have hBridge10 : (q11EdgeS002G018082F04LogY ^ 2) = N3.frac (80090246201573751501121) (3671136678570374115471681) := hBridge9.trans hBridge8
  have hInt11 : (3671136678570374115471681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3671136678570374115471681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13477244512744718355305117410431538491097112965761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (80090246201573751501121 : Int) * (80090246201573751501121 : Int) * (13477244512744718355305117410431538491097112965761 : Int) = (6414447536628698730367277625767680600864256641 : Int) * 3671136678570374115471681 * 3671136678570374115471681 := rfl
  have hBridge15 : (q11EdgeS002G018082F04LogP1 * (q11EdgeS002G018082F04LogY ^ 2)) = N3.frac (6414447536628698730367277625767680600864256641) (13477244512744718355305117410431538491097112965761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13477244512744718355305117410431538491097112965761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13477244512744718355305117410431538491097112965761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6414447536628698730367277625767680600864256641 : Int) * 13477244512744718355305117410431538491097112965761 = (6414447536628698730367277625767680600864256641 : Int) * 13477244512744718355305117410431538491097112965761 := rfl
  have hBridge19 : (q11EdgeS002G018082F04LogP1 * (q11EdgeS002G018082F04LogY ^ 2)) = q11EdgeS002G018082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082F04LogY ^ 2) 1 q11EdgeS002G018082F04LogP1 q11EdgeS002G018082F04LogP2 q11EdgeS002G018082F04LogP1_exact hBridge19
theorem q11EdgeS002G018082F04LogP3_exact : (q11EdgeS002G018082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G018082F04LogP3 := by
  have hBridge1 : q11EdgeS002G018082F04LogP3 = N3.frac (513734682455670745740373996730009373317392291373291609338727543194561) (49476806656798445422892787528378954159130041488732274975878133017318114241) := rfl
  have hBridge2 : q11EdgeS002G018082F04LogP2 = N3.frac (6414447536628698730367277625767680600864256641) (13477244512744718355305117410431538491097112965761) := rfl
  have hBridge3 : q11EdgeS002G018082F04LogY = N3.frac (-283002201761) (1916021053791) := rfl
  have hInt4 : (1916021053791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916021053791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3671136678570374115471681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283002201761 : Int) * (-283002201761 : Int) * (3671136678570374115471681 : Int) = (80090246201573751501121 : Int) * 1916021053791 * 1916021053791 := rfl
  have hBridge8 : (q11EdgeS002G018082F04LogY * q11EdgeS002G018082F04LogY) = N3.frac (80090246201573751501121) (3671136678570374115471681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082F04LogY ^ 2) = (q11EdgeS002G018082F04LogY * q11EdgeS002G018082F04LogY) := pow_two q11EdgeS002G018082F04LogY
  have hBridge10 : (q11EdgeS002G018082F04LogY ^ 2) = N3.frac (80090246201573751501121) (3671136678570374115471681) := hBridge9.trans hBridge8
  have hInt11 : (13477244512744718355305117410431538491097112965761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3671136678570374115471681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49476806656798445422892787528378954159130041488732274975878133017318114241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6414447536628698730367277625767680600864256641 : Int) * (80090246201573751501121 : Int) * (49476806656798445422892787528378954159130041488732274975878133017318114241 : Int) = (513734682455670745740373996730009373317392291373291609338727543194561 : Int) * 13477244512744718355305117410431538491097112965761 * 3671136678570374115471681 := rfl
  have hBridge15 : (q11EdgeS002G018082F04LogP2 * (q11EdgeS002G018082F04LogY ^ 2)) = N3.frac (513734682455670745740373996730009373317392291373291609338727543194561) (49476806656798445422892787528378954159130041488732274975878133017318114241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49476806656798445422892787528378954159130041488732274975878133017318114241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49476806656798445422892787528378954159130041488732274975878133017318114241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (513734682455670745740373996730009373317392291373291609338727543194561 : Int) * 49476806656798445422892787528378954159130041488732274975878133017318114241 = (513734682455670745740373996730009373317392291373291609338727543194561 : Int) * 49476806656798445422892787528378954159130041488732274975878133017318114241 := rfl
  have hBridge19 : (q11EdgeS002G018082F04LogP2 * (q11EdgeS002G018082F04LogY ^ 2)) = q11EdgeS002G018082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082F04LogY ^ 2) 2 q11EdgeS002G018082F04LogP2 q11EdgeS002G018082F04LogP3 q11EdgeS002G018082F04LogP2_exact hBridge19
theorem q11EdgeS002G018082F04LogP4_exact : (q11EdgeS002G018082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G018082F04LogP4 := by
  have hBridge1 : q11EdgeS002G018082F04LogP4 = N3.frac (41145137200161981340176686776832284731187465954675707698458859617937221364180668741512602881) (181636119656307620878597724839236566458760620158259458447109350288789203044431504141420897158309121) := rfl
  have hBridge2 : q11EdgeS002G018082F04LogP3 = N3.frac (513734682455670745740373996730009373317392291373291609338727543194561) (49476806656798445422892787528378954159130041488732274975878133017318114241) := rfl
  have hBridge3 : q11EdgeS002G018082F04LogY = N3.frac (-283002201761) (1916021053791) := rfl
  have hInt4 : (1916021053791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916021053791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3671136678570374115471681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283002201761 : Int) * (-283002201761 : Int) * (3671136678570374115471681 : Int) = (80090246201573751501121 : Int) * 1916021053791 * 1916021053791 := rfl
  have hBridge8 : (q11EdgeS002G018082F04LogY * q11EdgeS002G018082F04LogY) = N3.frac (80090246201573751501121) (3671136678570374115471681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082F04LogY ^ 2) = (q11EdgeS002G018082F04LogY * q11EdgeS002G018082F04LogY) := pow_two q11EdgeS002G018082F04LogY
  have hBridge10 : (q11EdgeS002G018082F04LogY ^ 2) = N3.frac (80090246201573751501121) (3671136678570374115471681) := hBridge9.trans hBridge8
  have hInt11 : (49476806656798445422892787528378954159130041488732274975878133017318114241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3671136678570374115471681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (181636119656307620878597724839236566458760620158259458447109350288789203044431504141420897158309121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (513734682455670745740373996730009373317392291373291609338727543194561 : Int) * (80090246201573751501121 : Int) * (181636119656307620878597724839236566458760620158259458447109350288789203044431504141420897158309121 : Int) = (41145137200161981340176686776832284731187465954675707698458859617937221364180668741512602881 : Int) * 49476806656798445422892787528378954159130041488732274975878133017318114241 * 3671136678570374115471681 := rfl
  have hBridge15 : (q11EdgeS002G018082F04LogP3 * (q11EdgeS002G018082F04LogY ^ 2)) = N3.frac (41145137200161981340176686776832284731187465954675707698458859617937221364180668741512602881) (181636119656307620878597724839236566458760620158259458447109350288789203044431504141420897158309121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (181636119656307620878597724839236566458760620158259458447109350288789203044431504141420897158309121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (181636119656307620878597724839236566458760620158259458447109350288789203044431504141420897158309121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41145137200161981340176686776832284731187465954675707698458859617937221364180668741512602881 : Int) * 181636119656307620878597724839236566458760620158259458447109350288789203044431504141420897158309121 = (41145137200161981340176686776832284731187465954675707698458859617937221364180668741512602881 : Int) * 181636119656307620878597724839236566458760620158259458447109350288789203044431504141420897158309121 := rfl
  have hBridge19 : (q11EdgeS002G018082F04LogP3 * (q11EdgeS002G018082F04LogY ^ 2)) = q11EdgeS002G018082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082F04LogY ^ 2) 3 q11EdgeS002G018082F04LogP3 q11EdgeS002G018082F04LogP4 q11EdgeS002G018082F04LogP3_exact hBridge19
theorem q11EdgeS002G018082F04LogP5_exact : (q11EdgeS002G018082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G018082F04LogP5 := by
  have hBridge1 : q11EdgeS002G018082F04LogP5 = N3.frac (3295324168358503986847141212635238792391713005885057833239836403711032641543120131447807523994324402912113699329601) (666811021023468202145013562846665547315371614404462678169053125550941185105785880073868459527516861929146167979331319502401) := rfl
  have hBridge2 : q11EdgeS002G018082F04LogP4 = N3.frac (41145137200161981340176686776832284731187465954675707698458859617937221364180668741512602881) (181636119656307620878597724839236566458760620158259458447109350288789203044431504141420897158309121) := rfl
  have hBridge3 : q11EdgeS002G018082F04LogY = N3.frac (-283002201761) (1916021053791) := rfl
  have hInt4 : (1916021053791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916021053791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3671136678570374115471681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283002201761 : Int) * (-283002201761 : Int) * (3671136678570374115471681 : Int) = (80090246201573751501121 : Int) * 1916021053791 * 1916021053791 := rfl
  have hBridge8 : (q11EdgeS002G018082F04LogY * q11EdgeS002G018082F04LogY) = N3.frac (80090246201573751501121) (3671136678570374115471681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082F04LogY ^ 2) = (q11EdgeS002G018082F04LogY * q11EdgeS002G018082F04LogY) := pow_two q11EdgeS002G018082F04LogY
  have hBridge10 : (q11EdgeS002G018082F04LogY ^ 2) = N3.frac (80090246201573751501121) (3671136678570374115471681) := hBridge9.trans hBridge8
  have hInt11 : (181636119656307620878597724839236566458760620158259458447109350288789203044431504141420897158309121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3671136678570374115471681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (666811021023468202145013562846665547315371614404462678169053125550941185105785880073868459527516861929146167979331319502401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41145137200161981340176686776832284731187465954675707698458859617937221364180668741512602881 : Int) * (80090246201573751501121 : Int) * (666811021023468202145013562846665547315371614404462678169053125550941185105785880073868459527516861929146167979331319502401 : Int) = (3295324168358503986847141212635238792391713005885057833239836403711032641543120131447807523994324402912113699329601 : Int) * 181636119656307620878597724839236566458760620158259458447109350288789203044431504141420897158309121 * 3671136678570374115471681 := rfl
  have hBridge15 : (q11EdgeS002G018082F04LogP4 * (q11EdgeS002G018082F04LogY ^ 2)) = N3.frac (3295324168358503986847141212635238792391713005885057833239836403711032641543120131447807523994324402912113699329601) (666811021023468202145013562846665547315371614404462678169053125550941185105785880073868459527516861929146167979331319502401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (666811021023468202145013562846665547315371614404462678169053125550941185105785880073868459527516861929146167979331319502401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (666811021023468202145013562846665547315371614404462678169053125550941185105785880073868459527516861929146167979331319502401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3295324168358503986847141212635238792391713005885057833239836403711032641543120131447807523994324402912113699329601 : Int) * 666811021023468202145013562846665547315371614404462678169053125550941185105785880073868459527516861929146167979331319502401 = (3295324168358503986847141212635238792391713005885057833239836403711032641543120131447807523994324402912113699329601 : Int) * 666811021023468202145013562846665547315371614404462678169053125550941185105785880073868459527516861929146167979331319502401 := rfl
  have hBridge19 : (q11EdgeS002G018082F04LogP4 * (q11EdgeS002G018082F04LogY ^ 2)) = q11EdgeS002G018082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082F04LogY ^ 2) 4 q11EdgeS002G018082F04LogP4 q11EdgeS002G018082F04LogP5 q11EdgeS002G018082F04LogP4_exact hBridge19
theorem q11EdgeS002G018082F04LogP6_exact : (q11EdgeS002G018082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G018082F04LogP6 := by
  have hBridge1 : q11EdgeS002G018082F04LogP6 = N3.frac (263923323957828855526903608065909377401795152782825080382269270093184290148581539038568782259633870761849529396667699995921188025099982721) (2447954396954214961964306724610325698376031051428369827193849264305713999438196967538445142977336749020093431620884972157855053475501186864327006081) := rfl
  have hBridge2 : q11EdgeS002G018082F04LogP5 = N3.frac (3295324168358503986847141212635238792391713005885057833239836403711032641543120131447807523994324402912113699329601) (666811021023468202145013562846665547315371614404462678169053125550941185105785880073868459527516861929146167979331319502401) := rfl
  have hBridge3 : q11EdgeS002G018082F04LogY = N3.frac (-283002201761) (1916021053791) := rfl
  have hInt4 : (1916021053791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916021053791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3671136678570374115471681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-283002201761 : Int) * (-283002201761 : Int) * (3671136678570374115471681 : Int) = (80090246201573751501121 : Int) * 1916021053791 * 1916021053791 := rfl
  have hBridge8 : (q11EdgeS002G018082F04LogY * q11EdgeS002G018082F04LogY) = N3.frac (80090246201573751501121) (3671136678570374115471681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082F04LogY ^ 2) = (q11EdgeS002G018082F04LogY * q11EdgeS002G018082F04LogY) := pow_two q11EdgeS002G018082F04LogY
  have hBridge10 : (q11EdgeS002G018082F04LogY ^ 2) = N3.frac (80090246201573751501121) (3671136678570374115471681) := hBridge9.trans hBridge8
  have hInt11 : (666811021023468202145013562846665547315371614404462678169053125550941185105785880073868459527516861929146167979331319502401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3671136678570374115471681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2447954396954214961964306724610325698376031051428369827193849264305713999438196967538445142977336749020093431620884972157855053475501186864327006081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3295324168358503986847141212635238792391713005885057833239836403711032641543120131447807523994324402912113699329601 : Int) * (80090246201573751501121 : Int) * (2447954396954214961964306724610325698376031051428369827193849264305713999438196967538445142977336749020093431620884972157855053475501186864327006081 : Int) = (263923323957828855526903608065909377401795152782825080382269270093184290148581539038568782259633870761849529396667699995921188025099982721 : Int) * 666811021023468202145013562846665547315371614404462678169053125550941185105785880073868459527516861929146167979331319502401 * 3671136678570374115471681 := rfl
  have hBridge15 : (q11EdgeS002G018082F04LogP5 * (q11EdgeS002G018082F04LogY ^ 2)) = N3.frac (263923323957828855526903608065909377401795152782825080382269270093184290148581539038568782259633870761849529396667699995921188025099982721) (2447954396954214961964306724610325698376031051428369827193849264305713999438196967538445142977336749020093431620884972157855053475501186864327006081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2447954396954214961964306724610325698376031051428369827193849264305713999438196967538445142977336749020093431620884972157855053475501186864327006081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2447954396954214961964306724610325698376031051428369827193849264305713999438196967538445142977336749020093431620884972157855053475501186864327006081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (263923323957828855526903608065909377401795152782825080382269270093184290148581539038568782259633870761849529396667699995921188025099982721 : Int) * 2447954396954214961964306724610325698376031051428369827193849264305713999438196967538445142977336749020093431620884972157855053475501186864327006081 = (263923323957828855526903608065909377401795152782825080382269270093184290148581539038568782259633870761849529396667699995921188025099982721 : Int) * 2447954396954214961964306724610325698376031051428369827193849264305713999438196967538445142977336749020093431620884972157855053475501186864327006081 := rfl
  have hBridge19 : (q11EdgeS002G018082F04LogP5 * (q11EdgeS002G018082F04LogY ^ 2)) = q11EdgeS002G018082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082F04LogY ^ 2) 5 q11EdgeS002G018082F04LogP5 q11EdgeS002G018082F04LogP6 q11EdgeS002G018082F04LogP5_exact hBridge19
def q11EdgeS002G018082F04LogPositive : QI := ⟨((1061386104589 : Rat) / 274877906944), ((2122772209215 : Rat) / 549755813888)⟩
theorem q11EdgeS002G018082F04LogPositive_exact : logPos q11EdgeS002G018082F04LogArgument q11EdgeS002G018082F04LogK = q11EdgeS002G018082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G018082F04LogArgument q11EdgeS002G018082F04LogK q11EdgeS002G018082F04LogDown q11EdgeS002G018082F04LogUp q11EdgeS002G018082F04LogY q11EdgeS002G018082F04LogH0 q11EdgeS002G018082F04LogP6 q11EdgeS002G018082F04LogPositive
    q11EdgeS002G018082F04LogDown_exact q11EdgeS002G018082F04LogUp_exact q11EdgeS002G018082F04LogY_exact q11EdgeS002G018082F04LogH0_exact q11EdgeS002G018082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082F04LogDown = N3.frac (816509426015) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G018082F04LogUp = N3.frac (25515919563) (34359738368) := rfl
  have hBridge6 : q11EdgeS002G018082F04LogY = N3.frac (-283002201761) (1916021053791) := rfl
  have hBridge7 : q11EdgeS002G018082F04LogH0 = N3.frac (258613968818542136340392747898148345091700353405167050444316288028064096010398095749768118971521124530431897483913260131343372) (256722243094035257825830221695966235716418071545718131095085453337112356265727563828439356918093991842721274672042558008424385) := rfl
  have hBridge8 : q11EdgeS002G018082F04LogP6 = N3.frac (263923323957828855526903608065909377401795152782825080382269270093184290148581539038568782259633870761849529396667699995921188025099982721) (2447954396954214961964306724610325698376031051428369827193849264305713999438196967538445142977336749020093431620884972157855053475501186864327006081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (816509426015 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 816509426014 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G018082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1916021053791 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1916021053790 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-283002201761 : Int) * 1 < (0 : Int) * 1916021053791 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 283002201760 rfl
  have hBridge16 : q11EdgeS002G018082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G018082F04LogY) = N3.frac (283002201761) (1916021053791) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-283002201761) (1916021053791))
  have hInt18 : (1916021053791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (256722243094035257825830221695966235716418071545718131095085453337112356265727563828439356918093991842721274672042558008424385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (491885222744622707005955600913360378171326855282942885774660715124168974421226348463881590977144816325676574630221739921700536403241093535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-283002201761 : Int) * (258613968818542136340392747898148345091700353405167050444316288028064096010398095749768118971521124530431897483913260131343372 : Int) * (491885222744622707005955600913360378171326855282942885774660715124168974421226348463881590977144816325676574630221739921700536403241093535 : Int) = (-73188322581798024466483798614652986635949637460924088989751662840216784129374757047306073774143873097434894236212488695513714322714078092 : Int) * 1916021053791 * 256722243094035257825830221695966235716418071545718131095085453337112356265727563828439356918093991842721274672042558008424385 := rfl
  have hBridge22 : (q11EdgeS002G018082F04LogY * q11EdgeS002G018082F04LogH0) = N3.frac (-73188322581798024466483798614652986635949637460924088989751662840216784129374757047306073774143873097434894236212488695513714322714078092) (491885222744622707005955600913360378171326855282942885774660715124168974421226348463881590977144816325676574630221739921700536403241093535) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (491885222744622707005955600913360378171326855282942885774660715124168974421226348463881590977144816325676574630221739921700536403241093535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (491885222744622707005955600913360378171326855282942885774660715124168974421226348463881590977144816325676574630221739921700536403241093535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-73188322581798024466483798614652986635949637460924088989751662840216784129374757047306073774143873097434894236212488695513714322714078092 : Int) * (491885222744622707005955600913360378171326855282942885774660715124168974421226348463881590977144816325676574630221739921700536403241093535 : Int) = (-146376645163596048932967597229305973271899274921848177979503325680433568258749514094612147548287746194869788472424977391027428645428156184 : Int) * 1 * 491885222744622707005955600913360378171326855282942885774660715124168974421226348463881590977144816325676574630221739921700536403241093535 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G018082F04LogY * q11EdgeS002G018082F04LogH0)) = N3.frac (-146376645163596048932967597229305973271899274921848177979503325680433568258749514094612147548287746194869788472424977391027428645428156184) (491885222744622707005955600913360378171326855282942885774660715124168974421226348463881590977144816325676574630221739921700536403241093535) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1916021053791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2447954396954214961964306724610325698376031051428369827193849264305713999438196967538445142977336749020093431620884972157855053475501186864327006081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4690332163284526872201989953816623878442171032533922872053227635828644219186235335720032282153082421088149503487525425557889134758364441057659037137337685103071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (283002201761 : Int) * (263923323957828855526903608065909377401795152782825080382269270093184290148581539038568782259633870761849529396667699995921188025099982721 : Int) * (4690332163284526872201989953816623878442171032533922872053227635828644219186235335720032282153082421088149503487525425557889134758364441057659037137337685103071 : Int) = (74690881776147246827332494853467352609404725791436884013914010981941543751584437378952940477716982179334339299838653035317506930534162442206055771681 : Int) * 1916021053791 * 2447954396954214961964306724610325698376031051428369827193849264305713999438196967538445142977336749020093431620884972157855053475501186864327006081 := rfl
  have hBridge32 : ((-q11EdgeS002G018082F04LogY) * q11EdgeS002G018082F04LogP6) = N3.frac (74690881776147246827332494853467352609404725791436884013914010981941543751584437378952940477716982179334339299838653035317506930534162442206055771681) (4690332163284526872201989953816623878442171032533922872053227635828644219186235335720032282153082421088149503487525425557889134758364441057659037137337685103071) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1916021053791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1916021053791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3671136678570374115471681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-283002201761 : Int) * (-283002201761 : Int) * (3671136678570374115471681 : Int) = (80090246201573751501121 : Int) * 1916021053791 * 1916021053791 := rfl
  have hBridge37 : (q11EdgeS002G018082F04LogY * q11EdgeS002G018082F04LogY) = N3.frac (80090246201573751501121) (3671136678570374115471681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G018082F04LogY ^ 2) = (q11EdgeS002G018082F04LogY * q11EdgeS002G018082F04LogY) := pow_two q11EdgeS002G018082F04LogY
  have hBridge39 : (q11EdgeS002G018082F04LogY ^ 2) = N3.frac (80090246201573751501121) (3671136678570374115471681) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3671136678570374115471681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3671136678570374115471681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3671136678570374115471681 - (80090246201573751501121 : Int) * 1) * (3671136678570374115471681 : Int) = (3591046432368800363970560 : Int) * 1 * 3671136678570374115471681 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G018082F04LogY ^ 2)) = N3.frac (3591046432368800363970560) (3671136678570374115471681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4690332163284526872201989953816623878442171032533922872053227635828644219186235335720032282153082421088149503487525425557889134758364441057659037137337685103071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3671136678570374115471681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4588006946161065112623052196984931975201934273796015764880103152474262046019563520068597662810048712000284839519727320498508299610565723313910959490271763496960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3591046432368800363970560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (74690881776147246827332494853467352609404725791436884013914010981941543751584437378952940477716982179334339299838653035317506930534162442206055771681 : Int) * 3671136678570374115471681 * (4588006946161065112623052196984931975201934273796015764880103152474262046019563520068597662810048712000284839519727320498508299610565723313910959490271763496960 : Int) = (74690881776147246827332494853467352609404725791436884013914010981941543751584437378952940477716982179334339299838653035317506930534162442206055771681 : Int) * 4690332163284526872201989953816623878442171032533922872053227635828644219186235335720032282153082421088149503487525425557889134758364441057659037137337685103071 * (3591046432368800363970560 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G018082F04LogY) * q11EdgeS002G018082F04LogP6) / ((1 : Rat) - (q11EdgeS002G018082F04LogY ^ 2))) = N3.frac (74690881776147246827332494853467352609404725791436884013914010981941543751584437378952940477716982179334339299838653035317506930534162442206055771681) (4588006946161065112623052196984931975201934273796015764880103152474262046019563520068597662810048712000284839519727320498508299610565723313910959490271763496960) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4588006946161065112623052196984931975201934273796015764880103152474262046019563520068597662810048712000284839519727320498508299610565723313910959490271763496960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2294003473080532556311526098492465987600967136898007882440051576237131023009781760034298831405024356000142419759863660249254149805282861656955479745135881748480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (74690881776147246827332494853467352609404725791436884013914010981941543751584437378952940477716982179334339299838653035317506930534162442206055771681 : Int) * (2294003473080532556311526098492465987600967136898007882440051576237131023009781760034298831405024356000142419759863660249254149805282861656955479745135881748480 : Int) = (74690881776147246827332494853467352609404725791436884013914010981941543751584437378952940477716982179334339299838653035317506930534162442206055771681 : Int) * 1 * 4588006946161065112623052196984931975201934273796015764880103152474262046019563520068597662810048712000284839519727320498508299610565723313910959490271763496960 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G018082F04LogY) * q11EdgeS002G018082F04LogP6) / ((1 : Rat) - (q11EdgeS002G018082F04LogY ^ 2)))) = N3.frac (74690881776147246827332494853467352609404725791436884013914010981941543751584437378952940477716982179334339299838653035317506930534162442206055771681) (2294003473080532556311526098492465987600967136898007882440051576237131023009781760034298831405024356000142419759863660249254149805282861656955479745135881748480) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS002G018082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS002G018082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G018082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G018082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((25515919563 : Int) * 1099511627776 - (816509426015 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G018082F04LogUp - q11EdgeS002G018082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (816509426015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (816509426015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (816509426015 : Int) = (1 : Int) * 1099511627776 * (816509426015 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G018082F04LogUp - q11EdgeS002G018082F04LogDown) / q11EdgeS002G018082F04LogDown) = N3.frac (1) (816509426015) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (491885222744622707005955600913360378171326855282942885774660715124168974421226348463881590977144816325676574630221739921700536403241093535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2294003473080532556311526098492465987600967136898007882440051576237131023009781760034298831405024356000142419759863660249254149805282861656955479745135881748480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (176638267427201006835987509583919881045274469541146606947883971370259088771753195522641010018186875412010966321509501839192569535006780347585571940375462894632960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-146376645163596048932967597229305973271899274921848177979503325680433568258749514094612147548287746194869788472424977391027428645428156184 : Int) * 2294003473080532556311526098492465987600967136898007882440051576237131023009781760034298831405024356000142419759863660249254149805282861656955479745135881748480 - (74690881776147246827332494853467352609404725791436884013914010981941543751584437378952940477716982179334339299838653035317506930534162442206055771681 : Int) * 491885222744622707005955600913360378171326855282942885774660715124168974421226348463881590977144816325676574630221739921700536403241093535) * (176638267427201006835987509583919881045274469541146606947883971370259088771753195522641010018186875412010966321509501839192569535006780347585571940375462894632960 : Int) = (-52564532945435738679078781122078231596929798692835157294779175244544712665514375380352438239230852760993565362616988838186184834036834839742932400568530900213741 : Int) * 491885222744622707005955600913360378171326855282942885774660715124168974421226348463881590977144816325676574630221739921700536403241093535 * 2294003473080532556311526098492465987600967136898007882440051576237131023009781760034298831405024356000142419759863660249254149805282861656955479745135881748480 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G018082F04LogY * q11EdgeS002G018082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G018082F04LogY) * q11EdgeS002G018082F04LogP6) / ((1 : Rat) - (q11EdgeS002G018082F04LogY ^ 2))))) = N3.frac (-52564532945435738679078781122078231596929798692835157294779175244544712665514375380352438239230852760993565362616988838186184834036834839742932400568530900213741) (176638267427201006835987509583919881045274469541146606947883971370259088771753195522641010018186875412010966321509501839192569535006780347585571940375462894632960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G018082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (176638267427201006835987509583919881045274469541146606947883971370259088771753195522641010018186875412010966321509501839192569535006780347585571940375462894632960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (16845537893982029613112212141410816292312094644655857748783490311647328259635276367439366342371642628861519462729406532210595086575201067694241708791300096000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-52564532945435738679078781122078231596929798692835157294779175244544712665514375380352438239230852760993565362616988838186184834036834839742932400568530900213741 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 176638267427201006835987509583919881045274469541146606947883971370259088771753195522641010018186875412010966321509501839192569535006780347585571940375462894632960) * (16845537893982029613112212141410816292312094644655857748783490311647328259635276367439366342371642628861519462729406532210595086575201067694241708791300096000000000000000000000 : Int) = (65045678074980952860499875006485915289513257117807303193820303738859716501002782918665494592515883633610644507007615832388830120653115767237394161597471038215046789975731996067 : Int) * 176638267427201006835987509583919881045274469541146606947883971370259088771753195522641010018186875412010966321509501839192569535006780347585571940375462894632960 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G018082F04LogY * q11EdgeS002G018082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G018082F04LogY) * q11EdgeS002G018082F04LogP6) / ((1 : Rat) - (q11EdgeS002G018082F04LogY ^ 2))))) + ((q11EdgeS002G018082F04LogK : Rat) * L2.lo)) = N3.frac (65045678074980952860499875006485915289513257117807303193820303738859716501002782918665494592515883633610644507007615832388830120653115767237394161597471038215046789975731996067) (16845537893982029613112212141410816292312094644655857748783490311647328259635276367439366342371642628861519462729406532210595086575201067694241708791300096000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (491885222744622707005955600913360378171326855282942885774660715124168974421226348463881590977144816325676574630221739921700536403241093535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2294003473080532556311526098492465987600967136898007882440051576237131023009781760034298831405024356000142419759863660249254149805282861656955479745135881748480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (58879422475733668945329169861306627015091489847048868982627990456753029590584398507547003339395625137336988773836500613064189845002260115861857313458487631544320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-146376645163596048932967597229305973271899274921848177979503325680433568258749514094612147548287746194869788472424977391027428645428156184 : Int) * 2294003473080532556311526098492465987600967136898007882440051576237131023009781760034298831405024356000142419759863660249254149805282861656955479745135881748480 + (74690881776147246827332494853467352609404725791436884013914010981941543751584437378952940477716982179334339299838653035317506930534162442206055771681 : Int) * 491885222744622707005955600913360378171326855282942885774660715124168974421226348463881590977144816325676574630221739921700536403241093535) * (58879422475733668945329169861306627015091489847048868982627990456753029590584398507547003339395625137336988773836500613064189845002260115861857313458487631544320 : Int) = (-17521510977977780961850701703556342463165275463662276507632631702133984991431792547536144960957366642475050035666500195337010755532646257480223794822932770458289 : Int) * 491885222744622707005955600913360378171326855282942885774660715124168974421226348463881590977144816325676574630221739921700536403241093535 * 2294003473080532556311526098492465987600967136898007882440051576237131023009781760034298831405024356000142419759863660249254149805282861656955479745135881748480 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G018082F04LogY * q11EdgeS002G018082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G018082F04LogY) * q11EdgeS002G018082F04LogP6) / ((1 : Rat) - (q11EdgeS002G018082F04LogY ^ 2))))) = N3.frac (-17521510977977780961850701703556342463165275463662276507632631702133984991431792547536144960957366642475050035666500195337010755532646257480223794822932770458289) (58879422475733668945329169861306627015091489847048868982627990456753029590584398507547003339395625137336988773836500613064189845002260115861857313458487631544320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (58879422475733668945329169861306627015091489847048868982627990456753029590584398507547003339395625137336988773836500613064189845002260115861857313458487631544320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (816509426015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (58879422475733668945329169861306627015091489847048868982627990456753029590584398507547003339395625137336988773836500613064189845002260115861857313458487631544320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-17521510977977780961850701703556342463165275463662276507632631702133984991431792547536144960957366642475050035666500195337010755532646257480223794822932770458289 : Int) * 816509426015 + (1 : Int) * 58879422475733668945329169861306627015091489847048868982627990456753029590584398507547003339395625137336988773836500613064189845002260115861857313458487631544320) * (58879422475733668945329169861306627015091489847048868982627990456753029590584398507547003339395625137336988773836500613064189845002260115861857313458487631544320 : Int) = (-17521510977905669825592181643432197161553724383429042037117712806482553519749086514066123748972611569776569884811683503348185815459962006871325133612953821121201 : Int) * 58879422475733668945329169861306627015091489847048868982627990456753029590584398507547003339395625137336988773836500613064189845002260115861857313458487631544320 * 816509426015 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G018082F04LogY * q11EdgeS002G018082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G018082F04LogY) * q11EdgeS002G018082F04LogP6) / ((1 : Rat) - (q11EdgeS002G018082F04LogY ^ 2))))) + ((q11EdgeS002G018082F04LogUp - q11EdgeS002G018082F04LogDown) / q11EdgeS002G018082F04LogDown)) = N3.frac (-17521510977905669825592181643432197161553724383429042037117712806482553519749086514066123748972611569776569884811683503348185815459962006871325133612953821121201) (58879422475733668945329169861306627015091489847048868982627990456753029590584398507547003339395625137336988773836500613064189845002260115861857313458487631544320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G018082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (58879422475733668945329169861306627015091489847048868982627990456753029590584398507547003339395625137336988773836500613064189845002260115861857313458487631544320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (5615179297994009871037404047136938764104031548218619249594496770549109419878425455813122114123880876287173154243135510736865028858400355898080569597100032000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-17521510977905669825592181643432197161553724383429042037117712806482553519749086514066123748972611569776569884811683503348185815459962006871325133612953821121201 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 58879422475733668945329169861306627015091489847048868982627990456753029590584398507547003339395625137336988773836500613064189845002260115861857313458487631544320) * (5615179297994009871037404047136938764104031548218619249594496770549109419878425455813122114123880876287173154243135510736865028858400355898080569597100032000000000000000000000 : Int) = (21681892692032845988905500893413371952675217995823881085946746564710286224540372234458971599049977912736538362951000130057118495671768856609067618715032197081548705422025817631 : Int) * 58879422475733668945329169861306627015091489847048868982627990456753029590584398507547003339395625137336988773836500613064189845002260115861857313458487631544320 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G018082F04LogY * q11EdgeS002G018082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G018082F04LogY) * q11EdgeS002G018082F04LogP6) / ((1 : Rat) - (q11EdgeS002G018082F04LogY ^ 2))))) + ((q11EdgeS002G018082F04LogUp - q11EdgeS002G018082F04LogDown) / q11EdgeS002G018082F04LogDown)) + ((q11EdgeS002G018082F04LogK : Rat) * L2.hi)) = N3.frac (21681892692032845988905500893413371952675217995823881085946746564710286224540372234458971599049977912736538362951000130057118495671768856609067618715032197081548705422025817631) (5615179297994009871037404047136938764104031548218619249594496770549109419878425455813122114123880876287173154243135510736865028858400355898080569597100032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (16845537893982029613112212141410816292312094644655857748783490311647328259635276367439366342371642628861519462729406532210595086575201067694241708791300096000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4245544418356 : Int) * 16845537893982029613112212141410816292312094644655857748783490311647328259635276367439366342371642628861519462729406532210595086575201067694241708791300096000000000000000000000 ≤ (65045678074980952860499875006485915289513257117807303193820303738859716501002782918665494592515883633610644507007615832388830120653115767237394161597471038215046789975731996067 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16088553326886614559402000598647303762450040690846846214068287876805825108189057939846378788062900236524846687613892785102312483658787633718471847475835406220686532752799956992 rfl
  have hInt115 : (65045678074980952860499875006485915289513257117807303193820303738859716501002782918665494592515883633610644507007615832388830120653115767237394161597471038215046789975731996067 : Int) * 1099511627776 < ((4245544418356 : Int)+1) * 16845537893982029613112212141410816292312094644655857748783490311647328259635276367439366342371642628861519462729406532210595086575201067694241708791300096000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 756984567095415053710211542763512529862053953809011534715202434841503151446218427592987554308742392336672775115513747108282602916413433975769861315464689779313467247200043007 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G018082F04LogY * q11EdgeS002G018082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G018082F04LogY) * q11EdgeS002G018082F04LogP6) / ((1 : Rat) - (q11EdgeS002G018082F04LogY ^ 2))))) + ((q11EdgeS002G018082F04LogK : Rat) * L2.lo))) = N3.frac (4245544418356) 1099511627776 := root129_rdn_cert (4245544418356 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (5615179297994009871037404047136938764104031548218619249594496770549109419878425455813122114123880876287173154243135510736865028858400355898080569597100032000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4245544418430 : Int)-1) * 5615179297994009871037404047136938764104031548218619249594496770549109419878425455813122114123880876287173154243135510736865028858400355898080569597100032000000000000000000000 < (21681892692032845988905500893413371952675217995823881085946746564710286224540372234458971599049977912736538362951000130057118495671768856609067618715032197081548705422025817631 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5054035460218867749673284759435935807877530054113687616105517593618739254587418243564028232696732156130178329508536836877345366895181287512058291005963985597123786958130118655 rfl
  have hInt119 : (21681892692032845988905500893413371952675217995823881085946746564710286224540372234458971599049977912736538362951000130057118495671768856609067618715032197081548705422025817631 : Int) * 1099511627776 ≤ (4245544418430 : Int) * 5615179297994009871037404047136938764104031548218619249594496770549109419878425455813122114123880876287173154243135510736865028858400355898080569597100032000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 561143837775142121364119287701002956226501494104931633488979176930370165291007212249093881427148720156994824734598673859519661963219068386022278591136046402876213041869881344 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G018082F04LogY * q11EdgeS002G018082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G018082F04LogY) * q11EdgeS002G018082F04LogP6) / ((1 : Rat) - (q11EdgeS002G018082F04LogY ^ 2))))) + ((q11EdgeS002G018082F04LogUp - q11EdgeS002G018082F04LogDown) / q11EdgeS002G018082F04LogDown)) + ((q11EdgeS002G018082F04LogK : Rat) * L2.hi))) = N3.frac (4245544418430) 1099511627776 := root129_rup_cert (4245544418430 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G018082F04LogPositive.lo = N3.frac (1061386104589) (274877906944) := rfl
  have hBridge122 : q11EdgeS002G018082F04LogPositive.hi = N3.frac (2122772209215) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4245544418356 : Int) * 274877906944 = (1061386104589 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G018082F04LogY * q11EdgeS002G018082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G018082F04LogY) * q11EdgeS002G018082F04LogP6) / ((1 : Rat) - (q11EdgeS002G018082F04LogY ^ 2))))) + ((q11EdgeS002G018082F04LogK : Rat) * L2.lo))) = q11EdgeS002G018082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4245544418430 : Int) * 549755813888 = (2122772209215 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G018082F04LogY * q11EdgeS002G018082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G018082F04LogY) * q11EdgeS002G018082F04LogP6) / ((1 : Rat) - (q11EdgeS002G018082F04LogY ^ 2))))) + ((q11EdgeS002G018082F04LogUp - q11EdgeS002G018082F04LogDown) / q11EdgeS002G018082F04LogDown)) + ((q11EdgeS002G018082F04LogK : Rat) * L2.hi))) = q11EdgeS002G018082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G018082F04LogValue : QI := ⟨((1061386104589 : Rat) / 274877906944), ((2122772209215 : Rat) / 549755813888)⟩
theorem q11EdgeS002G018082F04LogValue_exact : logI q11EdgeS002G018082F04LogArgument = q11EdgeS002G018082F04LogValue := by
  refine q11LogI082_exact q11EdgeS002G018082F04LogArgument q11EdgeS002G018082F04LogK q11EdgeS002G018082F04LogPositive q11EdgeS002G018082F04LogValue q11EdgeS002G018082F04LogK_exact q11EdgeS002G018082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082F04LogArgument = N3.frac (293415923092573230783317647314617787350041) (6173654601676642407004213614276025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6173654601676642407004213614276025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6173654601676642407004213614276024999999 rfl
  have hInt7 : (0 : Int) * 6173654601676642407004213614276025000000 < (293415923092573230783317647314617787350041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293415923092573230783317647314617787350040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G018082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G018082F04LogPositive.lo = N3.frac (1061386104589) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G018082F04LogPositive.hi = N3.frac (2122772209215) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G018082F04LogValue.lo = N3.frac (1061386104589) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G018082F04LogValue.hi = N3.frac (2122772209215) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1061386104589 : Int) * 274877906944 = (1061386104589 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G018082F04LogPositive.lo = q11EdgeS002G018082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2122772209215 : Int) * 549755813888 = (2122772209215 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G018082F04LogPositive.hi = q11EdgeS002G018082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G018082F04AtanMagnitude : Rat := ((541509501783921378821 : Rat) / 13541882081250000000)
def q11EdgeS002G018082F04AtanReduced : Rat := ((13541882081250000000 : Rat) / 541509501783921378821)
def q11EdgeS002G018082F04AtanRatio : Rat := ((13541882081250000000 : Rat) / 541509501783921378821)
def q11EdgeS002G018082F04AtanDown : Rat := ((6874051499 : Rat) / 274877906944)
def q11EdgeS002G018082F04AtanUp : Rat := ((27496205997 : Rat) / 1099511627776)
def q11EdgeS002G018082F04AtanIndex : Nat := 0
theorem q11EdgeS002G018082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G018082F04AtanArgument = q11EdgeS002G018082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G018082F04AtanArgument = N3.frac (541509501783921378821) (13541882081250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13541882081250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13541882081249999999 rfl
  have hInt5 : (0 : Int) * 13541882081250000000 ≤ (541509501783921378821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 541509501783921378821 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G018082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G018082F04AtanMagnitude = N3.frac (541509501783921378821) (13541882081250000000) := rfl
  have hInt8 : (13541882081250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13541882081250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (541509501783921378821 : Int) * 13541882081250000000 = (541509501783921378821 : Int) * 13541882081250000000 := rfl
  have hBridge11 : q11EdgeS002G018082F04AtanArgument = q11EdgeS002G018082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G018082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G018082F04AtanMagnitude = q11EdgeS002G018082F04AtanReduced := by
  have hBridge1 : q11EdgeS002G018082F04AtanMagnitude = N3.frac (541509501783921378821) (13541882081250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13541882081250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13541882081249999999 rfl
  have hInt5 : (1 : Int) * 13541882081250000000 < (541509501783921378821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 527967619702671378820 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G018082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (13541882081250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (541509501783921378821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (541509501783921378821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 13541882081250000000 * (541509501783921378821 : Int) = (13541882081250000000 : Int) * 1 * (541509501783921378821 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G018082F04AtanMagnitude) = N3.frac (13541882081250000000) (541509501783921378821) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G018082F04AtanReduced = N3.frac (13541882081250000000) (541509501783921378821) := rfl
  have hInt14 : (541509501783921378821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (541509501783921378821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (13541882081250000000 : Int) * 541509501783921378821 = (13541882081250000000 : Int) * 541509501783921378821 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G018082F04AtanMagnitude) = q11EdgeS002G018082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G018082F04AtanIndex_exact : atIdx q11EdgeS002G018082F04AtanReduced = q11EdgeS002G018082F04AtanIndex := by
  have hBridge1 : q11EdgeS002G018082F04AtanReduced = N3.frac (13541882081250000000) (541509501783921378821) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (541509501783921378821 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 541509501783921378820 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (13541882081250000000 : Int) * 8 < (1 : Int) * 541509501783921378821 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 433174445133921378820 rfl
  have hBridge13 : q11EdgeS002G018082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G018082F04AtanIndex]
theorem q11EdgeS002G018082F04AtanRatio_exact : (q11EdgeS002G018082F04AtanReduced - (q11EdgeS002G018082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G018082F04AtanReduced * ((q11EdgeS002G018082F04AtanIndex : Rat) / 4)) = q11EdgeS002G018082F04AtanRatio := by
  have hBridge1 : q11EdgeS002G018082F04AtanReduced = N3.frac (13541882081250000000) (541509501783921378821) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G018082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G018082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G018082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G018082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (541509501783921378821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (541509501783921378821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((13541882081250000000 : Int) * 1 - (0 : Int) * 541509501783921378821) * (541509501783921378821 : Int) = (13541882081250000000 : Int) * 541509501783921378821 * 1 := rfl
  have hBridge16 : (q11EdgeS002G018082F04AtanReduced - ((q11EdgeS002G018082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (13541882081250000000) (541509501783921378821) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (541509501783921378821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13541882081250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 541509501783921378821 * 1 := rfl
  have hBridge22 : (q11EdgeS002G018082F04AtanReduced * ((q11EdgeS002G018082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G018082F04AtanReduced * ((q11EdgeS002G018082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (541509501783921378821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (541509501783921378821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (13541882081250000000 : Int) * 1 * (541509501783921378821 : Int) = (13541882081250000000 : Int) * 541509501783921378821 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G018082F04AtanReduced - ((q11EdgeS002G018082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G018082F04AtanReduced * ((q11EdgeS002G018082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (13541882081250000000) (541509501783921378821) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G018082F04AtanRatio = N3.frac (13541882081250000000) (541509501783921378821) := rfl
  have hInt35 : (541509501783921378821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (541509501783921378821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (13541882081250000000 : Int) * 541509501783921378821 = (13541882081250000000 : Int) * 541509501783921378821 := rfl
  have hBridge38 : ((q11EdgeS002G018082F04AtanReduced - ((q11EdgeS002G018082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G018082F04AtanReduced * ((q11EdgeS002G018082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G018082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G018082F04AtanDown_exact : rdn q11EdgeS002G018082F04AtanRatio = q11EdgeS002G018082F04AtanDown := by
  have hBridge1 : q11EdgeS002G018082F04AtanRatio = N3.frac (13541882081250000000) (541509501783921378821) := rfl
  have hInt2 : 0 < (541509501783921378821 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (27496205996 : Int) * 541509501783921378821 ≤ (13541882081250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 463802476069432389284 rfl
  have hInt4 : (13541882081250000000 : Int) * 1099511627776 < ((27496205996 : Int)+1) * 541509501783921378821 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77707025714488989536 rfl
  have hBridge5 : (rdn q11EdgeS002G018082F04AtanRatio) = N3.frac (27496205996) 1099511627776 := root129_rdn_cert (27496205996 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G018082F04AtanDown = N3.frac (6874051499) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27496205996 : Int) * 274877906944 = (6874051499 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G018082F04AtanRatio) = q11EdgeS002G018082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G018082F04AtanUp_exact : rup q11EdgeS002G018082F04AtanRatio = q11EdgeS002G018082F04AtanUp := by
  have hBridge1 : q11EdgeS002G018082F04AtanRatio = N3.frac (13541882081250000000) (541509501783921378821) := rfl
  have hInt2 : 0 < (541509501783921378821 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((27496205997 : Int)-1) * 541509501783921378821 < (13541882081250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 463802476069432389283 rfl
  have hInt4 : (13541882081250000000 : Int) * 1099511627776 ≤ (27496205997 : Int) * 541509501783921378821 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77707025714488989537 rfl
  have hBridge5 : (rup q11EdgeS002G018082F04AtanRatio) = N3.frac (27496205997) 1099511627776 := root129_rup_cert (27496205997 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G018082F04AtanUp = N3.frac (27496205997) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27496205997 : Int) * 1099511627776 = (27496205997 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G018082F04AtanRatio) = q11EdgeS002G018082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G018082F04AtanH0 : Rat := ((1218745548245481779811703703450878067010799931477766075452318992425678612704068056131809901874137903153736133345756699 : Rat) / (495 * 2 ^ 380))
def q11EdgeS002G018082F04AtanH1 : Rat := ((5375757977887574633937797476962711217560798117344994339461327703568663868044776042398927473421 : Rat) / (495 * 2 ^ 304))
def q11EdgeS002G018082F04AtanH2 : Rat := ((42685488586257737112219691606746222902679676422458295816319456551406219 : Rat) / (495 * 2 ^ 228))
def q11EdgeS002G018082F04AtanH3 : Rat := ((564915313547020665028005399090360168508065527695 : Rat) / (693 * 2 ^ 152))
def q11EdgeS002G018082F04AtanH4 : Rat := ((830711227728959420287487 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G018082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G018082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G018082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G018082F04AtanP1 : Rat := ((47252584010904147001 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G018082F04AtanP2 : Rat := ((2232806695707554244345101589819417294001 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G018082F04AtanP3 : Rat := ((105505885969030498800285685047996021225504679801948539441001 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G018082F04AtanP4 : Rat := ((4985425740396486733199450449098645275183279180640695922587095236885921270588001 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G018082F04AtanP5 : Rat := ((235574248628208997801245176462624534901188110909228231303433196699782895944437249646388260610735001 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G018082F04AtanP6 : Rat := ((11131491974110066674851266512770651880869966021371433545744623017036879485175561233808562079486999798912736489559882001 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G018082F04AtanH6_exact : hsum (-q11EdgeS002G018082F04AtanDown ^ 2) 6 0 = q11EdgeS002G018082F04AtanH6 := by
  have hBridge1 : q11EdgeS002G018082F04AtanDown = N3.frac (6874051499) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6874051499 : Int) * (6874051499 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (47252584010904147001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G018082F04AtanDown * q11EdgeS002G018082F04AtanDown) = N3.frac (47252584010904147001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F04AtanDown ^ 2) = (q11EdgeS002G018082F04AtanDown * q11EdgeS002G018082F04AtanDown) := pow_two q11EdgeS002G018082F04AtanDown
  have hBridge8 : (q11EdgeS002G018082F04AtanDown ^ 2) = N3.frac (47252584010904147001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082F04AtanDown ^ 2)) = N3.frac (-47252584010904147001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47252584010904147001) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G018082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G018082F04AtanH5_exact : hsum (-q11EdgeS002G018082F04AtanDown ^ 2) 5 1 = q11EdgeS002G018082F04AtanH5 := by
  have hBridge1 : q11EdgeS002G018082F04AtanDown = N3.frac (6874051499) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6874051499 : Int) * (6874051499 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (47252584010904147001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G018082F04AtanDown * q11EdgeS002G018082F04AtanDown) = N3.frac (47252584010904147001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F04AtanDown ^ 2) = (q11EdgeS002G018082F04AtanDown * q11EdgeS002G018082F04AtanDown) := pow_two q11EdgeS002G018082F04AtanDown
  have hBridge8 : (q11EdgeS002G018082F04AtanDown ^ 2) = N3.frac (47252584010904147001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082F04AtanDown ^ 2)) = N3.frac (-47252584010904147001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47252584010904147001) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-47252584010904147001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G018082F04AtanDown ^ 2)) * q11EdgeS002G018082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G018082F04AtanDown ^ 2)) * q11EdgeS002G018082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G018082F04AtanDown ^ 2)) * q11EdgeS002G018082F04AtanH6)) = q11EdgeS002G018082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082F04AtanDown ^ 2) 5 0 q11EdgeS002G018082F04AtanH6 q11EdgeS002G018082F04AtanH5 q11EdgeS002G018082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9a1ae3cb03df1941 : q11EdgeS002G018082F04AtanH4 = N3.frac (830711227728959420287487) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G018082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F04AtanH4_exact : hsum (-q11EdgeS002G018082F04AtanDown ^ 2) 4 2 = q11EdgeS002G018082F04AtanH4 := by
  have hBridge1 : q11EdgeS002G018082F04AtanDown = N3.frac (6874051499) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6874051499 : Int) * (6874051499 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (47252584010904147001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G018082F04AtanDown * q11EdgeS002G018082F04AtanDown) = N3.frac (47252584010904147001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F04AtanDown ^ 2) = (q11EdgeS002G018082F04AtanDown * q11EdgeS002G018082F04AtanDown) := pow_two q11EdgeS002G018082F04AtanDown
  have hBridge8 : (q11EdgeS002G018082F04AtanDown ^ 2) = N3.frac (47252584010904147001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082F04AtanDown ^ 2)) = N3.frac (-47252584010904147001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47252584010904147001) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082F04AtanH4 = N3.frac (830711227728959420287487) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9a1ae3cb03df1941
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-47252584010904147001 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-47252584010904147001 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G018082F04AtanDown ^ 2)) * q11EdgeS002G018082F04AtanH5) = N3.frac (-47252584010904147001) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-47252584010904147001 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830711227728959420287487 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G018082F04AtanDown ^ 2)) * q11EdgeS002G018082F04AtanH5)) = N3.frac (830711227728959420287487) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830711227728959420287487 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830711227728959420287487 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G018082F04AtanDown ^ 2)) * q11EdgeS002G018082F04AtanH5)) = q11EdgeS002G018082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082F04AtanDown ^ 2) 4 1 q11EdgeS002G018082F04AtanH5 q11EdgeS002G018082F04AtanH4 q11EdgeS002G018082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_977a8929bc434904 : q11EdgeS002G018082F04AtanH3 = N3.frac (564915313547020665028005399090360168508065527695) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G018082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F04AtanH3_exact : hsum (-q11EdgeS002G018082F04AtanDown ^ 2) 3 3 = q11EdgeS002G018082F04AtanH3 := by
  have hBridge1 : q11EdgeS002G018082F04AtanDown = N3.frac (6874051499) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6874051499 : Int) * (6874051499 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (47252584010904147001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G018082F04AtanDown * q11EdgeS002G018082F04AtanDown) = N3.frac (47252584010904147001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F04AtanDown ^ 2) = (q11EdgeS002G018082F04AtanDown * q11EdgeS002G018082F04AtanDown) := pow_two q11EdgeS002G018082F04AtanDown
  have hBridge8 : (q11EdgeS002G018082F04AtanDown ^ 2) = N3.frac (47252584010904147001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082F04AtanDown ^ 2)) = N3.frac (-47252584010904147001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47252584010904147001) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082F04AtanH3 = N3.frac (564915313547020665028005399090360168508065527695) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_977a8929bc434904
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082F04AtanH4 = N3.frac (830711227728959420287487) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9a1ae3cb03df1941
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-47252584010904147001 : Int) * (830711227728959420287487 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-39253252077063981582263544519986499928876487 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082F04AtanDown ^ 2)) * q11EdgeS002G018082F04AtanH4) = N3.frac (-39253252077063981582263544519986499928876487) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-39253252077063981582263544519986499928876487 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564915313547020665028005399090360168508065527695 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G018082F04AtanDown ^ 2)) * q11EdgeS002G018082F04AtanH4)) = N3.frac (564915313547020665028005399090360168508065527695) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564915313547020665028005399090360168508065527695 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564915313547020665028005399090360168508065527695 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G018082F04AtanDown ^ 2)) * q11EdgeS002G018082F04AtanH4)) = q11EdgeS002G018082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082F04AtanDown ^ 2) 3 2 q11EdgeS002G018082F04AtanH4 q11EdgeS002G018082F04AtanH3 q11EdgeS002G018082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7420bdfc5648e88e : q11EdgeS002G018082F04AtanH2 = N3.frac (42685488586257737112219691606746222902679676422458295816319456551406219) (((495 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G018082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F04AtanH2_exact : hsum (-q11EdgeS002G018082F04AtanDown ^ 2) 2 4 = q11EdgeS002G018082F04AtanH2 := by
  have hBridge1 : q11EdgeS002G018082F04AtanDown = N3.frac (6874051499) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6874051499 : Int) * (6874051499 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (47252584010904147001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G018082F04AtanDown * q11EdgeS002G018082F04AtanDown) = N3.frac (47252584010904147001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F04AtanDown ^ 2) = (q11EdgeS002G018082F04AtanDown * q11EdgeS002G018082F04AtanDown) := pow_two q11EdgeS002G018082F04AtanDown
  have hBridge8 : (q11EdgeS002G018082F04AtanDown ^ 2) = N3.frac (47252584010904147001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082F04AtanDown ^ 2)) = N3.frac (-47252584010904147001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47252584010904147001) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082F04AtanH2 = N3.frac (42685488586257737112219691606746222902679676422458295816319456551406219) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_7420bdfc5648e88e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082F04AtanH3 = N3.frac (564915313547020665028005399090360168508065527695) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_977a8929bc434904
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-47252584010904147001 : Int) * (564915313547020665028005399090360168508065527695 : Int) * (((99 * 2 ^ 228 : Nat) : Int) : Int) = (-3813386901775264506572058218574416872312068569194198749732416670385 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082F04AtanDown ^ 2)) * q11EdgeS002G018082F04AtanH3) = N3.frac (-3813386901775264506572058218574416872312068569194198749732416670385) (((99 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 228 : Nat) : Int) + (-3813386901775264506572058218574416872312068569194198749732416670385 : Int) * 5) * (((495 * 2 ^ 228 : Nat) : Int) : Int) = (42685488586257737112219691606746222902679676422458295816319456551406219 : Int) * 5 * ((99 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G018082F04AtanDown ^ 2)) * q11EdgeS002G018082F04AtanH3)) = N3.frac (42685488586257737112219691606746222902679676422458295816319456551406219) (((495 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (42685488586257737112219691606746222902679676422458295816319456551406219 : Int) * ((495 * 2 ^ 228 : Nat) : Int) = (42685488586257737112219691606746222902679676422458295816319456551406219 : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G018082F04AtanDown ^ 2)) * q11EdgeS002G018082F04AtanH3)) = q11EdgeS002G018082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082F04AtanDown ^ 2) 2 3 q11EdgeS002G018082F04AtanH3 q11EdgeS002G018082F04AtanH2 q11EdgeS002G018082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4688fa70461bf175 : q11EdgeS002G018082F04AtanH1 = N3.frac (5375757977887574633937797476962711217560798117344994339461327703568663868044776042398927473421) (((495 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G018082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F04AtanH1_exact : hsum (-q11EdgeS002G018082F04AtanDown ^ 2) 1 5 = q11EdgeS002G018082F04AtanH1 := by
  have hBridge1 : q11EdgeS002G018082F04AtanDown = N3.frac (6874051499) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6874051499 : Int) * (6874051499 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (47252584010904147001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G018082F04AtanDown * q11EdgeS002G018082F04AtanDown) = N3.frac (47252584010904147001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F04AtanDown ^ 2) = (q11EdgeS002G018082F04AtanDown * q11EdgeS002G018082F04AtanDown) := pow_two q11EdgeS002G018082F04AtanDown
  have hBridge8 : (q11EdgeS002G018082F04AtanDown ^ 2) = N3.frac (47252584010904147001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082F04AtanDown ^ 2)) = N3.frac (-47252584010904147001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47252584010904147001) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082F04AtanH1 = N3.frac (5375757977887574633937797476962711217560798117344994339461327703568663868044776042398927473421) (((495 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_4688fa70461bf175
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082F04AtanH2 = N3.frac (42685488586257737112219691606746222902679676422458295816319456551406219) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_7420bdfc5648e88e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-47252584010904147001 : Int) * (42685488586257737112219691606746222902679676422458295816319456551406219 : Int) * (((495 * 2 ^ 304 : Nat) : Int) : Int) = (-2016999635468633810899140438047127615078441933077362218083082726902763330432861925241599219 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082F04AtanDown ^ 2)) * q11EdgeS002G018082F04AtanH2) = N3.frac (-2016999635468633810899140438047127615078441933077362218083082726902763330432861925241599219) (((495 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 304 : Nat) : Int) + (-2016999635468633810899140438047127615078441933077362218083082726902763330432861925241599219 : Int) * 3) * (((495 * 2 ^ 304 : Nat) : Int) : Int) = (5375757977887574633937797476962711217560798117344994339461327703568663868044776042398927473421 : Int) * 3 * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G018082F04AtanDown ^ 2)) * q11EdgeS002G018082F04AtanH2)) = N3.frac (5375757977887574633937797476962711217560798117344994339461327703568663868044776042398927473421) (((495 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (5375757977887574633937797476962711217560798117344994339461327703568663868044776042398927473421 : Int) * ((495 * 2 ^ 304 : Nat) : Int) = (5375757977887574633937797476962711217560798117344994339461327703568663868044776042398927473421 : Int) * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G018082F04AtanDown ^ 2)) * q11EdgeS002G018082F04AtanH2)) = q11EdgeS002G018082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082F04AtanDown ^ 2) 1 4 q11EdgeS002G018082F04AtanH2 q11EdgeS002G018082F04AtanH1 q11EdgeS002G018082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d58d5a437d0ca43a : q11EdgeS002G018082F04AtanH0 = N3.frac (1218745548245481779811703703450878067010799931477766075452318992425678612704068056131809901874137903153736133345756699) (((495 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G018082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F04AtanH0_exact : hsum (-q11EdgeS002G018082F04AtanDown ^ 2) 0 6 = q11EdgeS002G018082F04AtanH0 := by
  have hBridge1 : q11EdgeS002G018082F04AtanDown = N3.frac (6874051499) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6874051499 : Int) * (6874051499 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (47252584010904147001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G018082F04AtanDown * q11EdgeS002G018082F04AtanDown) = N3.frac (47252584010904147001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082F04AtanDown ^ 2) = (q11EdgeS002G018082F04AtanDown * q11EdgeS002G018082F04AtanDown) := pow_two q11EdgeS002G018082F04AtanDown
  have hBridge8 : (q11EdgeS002G018082F04AtanDown ^ 2) = N3.frac (47252584010904147001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082F04AtanDown ^ 2)) = N3.frac (-47252584010904147001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47252584010904147001) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082F04AtanH0 = N3.frac (1218745548245481779811703703450878067010799931477766075452318992425678612704068056131809901874137903153736133345756699) (((495 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d58d5a437d0ca43a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082F04AtanH1 = N3.frac (5375757977887574633937797476962711217560798117344994339461327703568663868044776042398927473421) (((495 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_4688fa70461bf175
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-47252584010904147001 : Int) * (5375757977887574633937797476962711217560798117344994339461327703568663868044776042398927473421 : Int) * (((495 * 2 ^ 380 : Nat) : Int) : Int) = (-254018455472420818179099647314985083854502202258680837331334768173404601626897158818960386364174483718920104360421 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082F04AtanDown ^ 2)) * q11EdgeS002G018082F04AtanH1) = N3.frac (-254018455472420818179099647314985083854502202258680837331334768173404601626897158818960386364174483718920104360421) (((495 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 380 : Nat) : Int) + (-254018455472420818179099647314985083854502202258680837331334768173404601626897158818960386364174483718920104360421 : Int) * 1) * (((495 * 2 ^ 380 : Nat) : Int) : Int) = (1218745548245481779811703703450878067010799931477766075452318992425678612704068056131809901874137903153736133345756699 : Int) * 1 * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G018082F04AtanDown ^ 2)) * q11EdgeS002G018082F04AtanH1)) = N3.frac (1218745548245481779811703703450878067010799931477766075452318992425678612704068056131809901874137903153736133345756699) (((495 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1218745548245481779811703703450878067010799931477766075452318992425678612704068056131809901874137903153736133345756699 : Int) * ((495 * 2 ^ 380 : Nat) : Int) = (1218745548245481779811703703450878067010799931477766075452318992425678612704068056131809901874137903153736133345756699 : Int) * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G018082F04AtanDown ^ 2)) * q11EdgeS002G018082F04AtanH1)) = q11EdgeS002G018082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082F04AtanDown ^ 2) 0 5 q11EdgeS002G018082F04AtanH1 q11EdgeS002G018082F04AtanH0 q11EdgeS002G018082F04AtanH1_exact hBridge33
theorem q11EdgeS002G018082F04AtanP0_exact : (q11EdgeS002G018082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G018082F04AtanP0 := by
  have hBridge1 : q11EdgeS002G018082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G018082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_796fa0536ec48672 : q11EdgeS002G018082F04AtanP1 = N3.frac (47252584010904147001) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G018082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F04AtanP1_exact : (q11EdgeS002G018082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G018082F04AtanP1 := by
  have hBridge1 : q11EdgeS002G018082F04AtanP1 = N3.frac (47252584010904147001) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_796fa0536ec48672
  have hBridge2 : q11EdgeS002G018082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G018082F04AtanDown = N3.frac (6874051499) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6874051499 : Int) * (6874051499 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (47252584010904147001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G018082F04AtanDown * q11EdgeS002G018082F04AtanDown) = N3.frac (47252584010904147001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082F04AtanDown ^ 2) = (q11EdgeS002G018082F04AtanDown * q11EdgeS002G018082F04AtanDown) := pow_two q11EdgeS002G018082F04AtanDown
  have hBridge10 : (q11EdgeS002G018082F04AtanDown ^ 2) = N3.frac (47252584010904147001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (47252584010904147001 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (47252584010904147001 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082F04AtanP0 * (q11EdgeS002G018082F04AtanDown ^ 2)) = N3.frac (47252584010904147001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47252584010904147001 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (47252584010904147001 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082F04AtanP0 * (q11EdgeS002G018082F04AtanDown ^ 2)) = q11EdgeS002G018082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082F04AtanDown ^ 2) 0 q11EdgeS002G018082F04AtanP0 q11EdgeS002G018082F04AtanP1 q11EdgeS002G018082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_979e963fa0486c1b : q11EdgeS002G018082F04AtanP2 = N3.frac (2232806695707554244345101589819417294001) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G018082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F04AtanP2_exact : (q11EdgeS002G018082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G018082F04AtanP2 := by
  have hBridge1 : q11EdgeS002G018082F04AtanP2 = N3.frac (2232806695707554244345101589819417294001) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_979e963fa0486c1b
  have hBridge2 : q11EdgeS002G018082F04AtanP1 = N3.frac (47252584010904147001) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_796fa0536ec48672
  have hBridge3 : q11EdgeS002G018082F04AtanDown = N3.frac (6874051499) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6874051499 : Int) * (6874051499 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (47252584010904147001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G018082F04AtanDown * q11EdgeS002G018082F04AtanDown) = N3.frac (47252584010904147001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082F04AtanDown ^ 2) = (q11EdgeS002G018082F04AtanDown * q11EdgeS002G018082F04AtanDown) := pow_two q11EdgeS002G018082F04AtanDown
  have hBridge10 : (q11EdgeS002G018082F04AtanDown ^ 2) = N3.frac (47252584010904147001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47252584010904147001 : Int) * (47252584010904147001 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (2232806695707554244345101589819417294001 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082F04AtanP1 * (q11EdgeS002G018082F04AtanDown ^ 2)) = N3.frac (2232806695707554244345101589819417294001) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2232806695707554244345101589819417294001 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (2232806695707554244345101589819417294001 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082F04AtanP1 * (q11EdgeS002G018082F04AtanDown ^ 2)) = q11EdgeS002G018082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082F04AtanDown ^ 2) 1 q11EdgeS002G018082F04AtanP1 q11EdgeS002G018082F04AtanP2 q11EdgeS002G018082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_477e5fb60d5a1fa0 : q11EdgeS002G018082F04AtanP3 = N3.frac (105505885969030498800285685047996021225504679801948539441001) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G018082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F04AtanP3_exact : (q11EdgeS002G018082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G018082F04AtanP3 := by
  have hBridge1 : q11EdgeS002G018082F04AtanP3 = N3.frac (105505885969030498800285685047996021225504679801948539441001) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_477e5fb60d5a1fa0
  have hBridge2 : q11EdgeS002G018082F04AtanP2 = N3.frac (2232806695707554244345101589819417294001) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_979e963fa0486c1b
  have hBridge3 : q11EdgeS002G018082F04AtanDown = N3.frac (6874051499) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6874051499 : Int) * (6874051499 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (47252584010904147001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G018082F04AtanDown * q11EdgeS002G018082F04AtanDown) = N3.frac (47252584010904147001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082F04AtanDown ^ 2) = (q11EdgeS002G018082F04AtanDown * q11EdgeS002G018082F04AtanDown) := pow_two q11EdgeS002G018082F04AtanDown
  have hBridge10 : (q11EdgeS002G018082F04AtanDown ^ 2) = N3.frac (47252584010904147001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2232806695707554244345101589819417294001 : Int) * (47252584010904147001 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (105505885969030498800285685047996021225504679801948539441001 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082F04AtanP2 * (q11EdgeS002G018082F04AtanDown ^ 2)) = N3.frac (105505885969030498800285685047996021225504679801948539441001) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (105505885969030498800285685047996021225504679801948539441001 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (105505885969030498800285685047996021225504679801948539441001 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082F04AtanP2 * (q11EdgeS002G018082F04AtanDown ^ 2)) = q11EdgeS002G018082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082F04AtanDown ^ 2) 2 q11EdgeS002G018082F04AtanP2 q11EdgeS002G018082F04AtanP3 q11EdgeS002G018082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_77f1d87723fe320d : q11EdgeS002G018082F04AtanP4 = N3.frac (4985425740396486733199450449098645275183279180640695922587095236885921270588001) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G018082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F04AtanP4_exact : (q11EdgeS002G018082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G018082F04AtanP4 := by
  have hBridge1 : q11EdgeS002G018082F04AtanP4 = N3.frac (4985425740396486733199450449098645275183279180640695922587095236885921270588001) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_77f1d87723fe320d
  have hBridge2 : q11EdgeS002G018082F04AtanP3 = N3.frac (105505885969030498800285685047996021225504679801948539441001) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_477e5fb60d5a1fa0
  have hBridge3 : q11EdgeS002G018082F04AtanDown = N3.frac (6874051499) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6874051499 : Int) * (6874051499 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (47252584010904147001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G018082F04AtanDown * q11EdgeS002G018082F04AtanDown) = N3.frac (47252584010904147001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082F04AtanDown ^ 2) = (q11EdgeS002G018082F04AtanDown * q11EdgeS002G018082F04AtanDown) := pow_two q11EdgeS002G018082F04AtanDown
  have hBridge10 : (q11EdgeS002G018082F04AtanDown ^ 2) = N3.frac (47252584010904147001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (105505885969030498800285685047996021225504679801948539441001 : Int) * (47252584010904147001 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (4985425740396486733199450449098645275183279180640695922587095236885921270588001 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082F04AtanP3 * (q11EdgeS002G018082F04AtanDown ^ 2)) = N3.frac (4985425740396486733199450449098645275183279180640695922587095236885921270588001) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4985425740396486733199450449098645275183279180640695922587095236885921270588001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (4985425740396486733199450449098645275183279180640695922587095236885921270588001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082F04AtanP3 * (q11EdgeS002G018082F04AtanDown ^ 2)) = q11EdgeS002G018082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082F04AtanDown ^ 2) 3 q11EdgeS002G018082F04AtanP3 q11EdgeS002G018082F04AtanP4 q11EdgeS002G018082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c9246188557ae31b : q11EdgeS002G018082F04AtanP5 = N3.frac (235574248628208997801245176462624534901188110909228231303433196699782895944437249646388260610735001) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G018082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F04AtanP5_exact : (q11EdgeS002G018082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G018082F04AtanP5 := by
  have hBridge1 : q11EdgeS002G018082F04AtanP5 = N3.frac (235574248628208997801245176462624534901188110909228231303433196699782895944437249646388260610735001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c9246188557ae31b
  have hBridge2 : q11EdgeS002G018082F04AtanP4 = N3.frac (4985425740396486733199450449098645275183279180640695922587095236885921270588001) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_77f1d87723fe320d
  have hBridge3 : q11EdgeS002G018082F04AtanDown = N3.frac (6874051499) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6874051499 : Int) * (6874051499 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (47252584010904147001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G018082F04AtanDown * q11EdgeS002G018082F04AtanDown) = N3.frac (47252584010904147001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082F04AtanDown ^ 2) = (q11EdgeS002G018082F04AtanDown * q11EdgeS002G018082F04AtanDown) := pow_two q11EdgeS002G018082F04AtanDown
  have hBridge10 : (q11EdgeS002G018082F04AtanDown ^ 2) = N3.frac (47252584010904147001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4985425740396486733199450449098645275183279180640695922587095236885921270588001 : Int) * (47252584010904147001 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (235574248628208997801245176462624534901188110909228231303433196699782895944437249646388260610735001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082F04AtanP4 * (q11EdgeS002G018082F04AtanDown ^ 2)) = N3.frac (235574248628208997801245176462624534901188110909228231303433196699782895944437249646388260610735001) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (235574248628208997801245176462624534901188110909228231303433196699782895944437249646388260610735001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (235574248628208997801245176462624534901188110909228231303433196699782895944437249646388260610735001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082F04AtanP4 * (q11EdgeS002G018082F04AtanDown ^ 2)) = q11EdgeS002G018082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082F04AtanDown ^ 2) 4 q11EdgeS002G018082F04AtanP4 q11EdgeS002G018082F04AtanP5 q11EdgeS002G018082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0bde9f6a2f0dd8af : q11EdgeS002G018082F04AtanP6 = N3.frac (11131491974110066674851266512770651880869966021371433545744623017036879485175561233808562079486999798912736489559882001) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G018082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F04AtanP6_exact : (q11EdgeS002G018082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G018082F04AtanP6 := by
  have hBridge1 : q11EdgeS002G018082F04AtanP6 = N3.frac (11131491974110066674851266512770651880869966021371433545744623017036879485175561233808562079486999798912736489559882001) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_0bde9f6a2f0dd8af
  have hBridge2 : q11EdgeS002G018082F04AtanP5 = N3.frac (235574248628208997801245176462624534901188110909228231303433196699782895944437249646388260610735001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c9246188557ae31b
  have hBridge3 : q11EdgeS002G018082F04AtanDown = N3.frac (6874051499) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6874051499 : Int) * (6874051499 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (47252584010904147001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G018082F04AtanDown * q11EdgeS002G018082F04AtanDown) = N3.frac (47252584010904147001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082F04AtanDown ^ 2) = (q11EdgeS002G018082F04AtanDown * q11EdgeS002G018082F04AtanDown) := pow_two q11EdgeS002G018082F04AtanDown
  have hBridge10 : (q11EdgeS002G018082F04AtanDown ^ 2) = N3.frac (47252584010904147001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (235574248628208997801245176462624534901188110909228231303433196699782895944437249646388260610735001 : Int) * (47252584010904147001 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (11131491974110066674851266512770651880869966021371433545744623017036879485175561233808562079486999798912736489559882001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082F04AtanP5 * (q11EdgeS002G018082F04AtanDown ^ 2)) = N3.frac (11131491974110066674851266512770651880869966021371433545744623017036879485175561233808562079486999798912736489559882001) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11131491974110066674851266512770651880869966021371433545744623017036879485175561233808562079486999798912736489559882001 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (11131491974110066674851266512770651880869966021371433545744623017036879485175561233808562079486999798912736489559882001 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082F04AtanP5 * (q11EdgeS002G018082F04AtanDown ^ 2)) = q11EdgeS002G018082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082F04AtanDown ^ 2) 5 q11EdgeS002G018082F04AtanP5 q11EdgeS002G018082F04AtanP6 q11EdgeS002G018082F04AtanP5_exact hBridge19
def q11EdgeS002G018082F04AtanSeries : QI := ⟨((8229033808020958101324836529213100284644227228739042448858989870310971408345766240657199223744304004139671154295049036807713211034726730934033917649163 : Rat) / (6435 * 2 ^ 494)), ((8229033808320299361614492535616764196971901797399664113027307286017054827089216388886058765810682407293281296420710320143579380642762214940807375380213 : Rat) / (6435 * 2 ^ 494))⟩
def q11EdgeS002G018082F04AtanShifted : QI := ⟨((8229033808020958101324836529213100284644227228739042448858989870310971408345766240657199223744304004139671154295049036807713211034726730934033917649163 : Rat) / (6435 * 2 ^ 494)), ((8229033808320299361614492535616764196971901797399664113027307286017054827089216388886058765810682407293281296420710320143579380642762214940807375380213 : Rat) / (6435 * 2 ^ 494))⟩
def q11EdgeS002G018082F04AtanPositive : QI := ⟨((9703939413959531919689110075690817586398589446463083201486791440529079564099271279737996422815139285002409485373414104354295074602082945694989647848938789428764121759 : Rat) / (122737884521484375 * 2 ^ 494)), ((9703939413965241401156076742633322485619248449389941802231200635843911580448469415249615309879467663919746028074130447396497432227066291042976783057828948118230492513 : Rat) / (122737884521484375 * 2 ^ 494))⟩
def q11EdgeS002G018082F04AtanValue : QI := ⟨((424904587479 : Rat) / 274877906944), ((849809174959 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_25e0ffc087243c47 : q11EdgeS002G018082F04AtanSeries.lo = N3.frac (8229033808020958101324836529213100284644227228739042448858989870310971408345766240657199223744304004139671154295049036807713211034726730934033917649163) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G018082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d43c03b0716b4d3a : q11EdgeS002G018082F04AtanSeries.hi = N3.frac (8229033808320299361614492535616764196971901797399664113027307286017054827089216388886058765810682407293281296420710320143579380642762214940807375380213) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G018082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F04AtanSeries_exact : atser q11EdgeS002G018082F04AtanRatio = q11EdgeS002G018082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G018082F04AtanRatio q11EdgeS002G018082F04AtanDown q11EdgeS002G018082F04AtanUp q11EdgeS002G018082F04AtanH0 q11EdgeS002G018082F04AtanP6 q11EdgeS002G018082F04AtanSeries
    q11EdgeS002G018082F04AtanDown_exact q11EdgeS002G018082F04AtanUp_exact q11EdgeS002G018082F04AtanH0_exact q11EdgeS002G018082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082F04AtanDown = N3.frac (6874051499) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G018082F04AtanUp = N3.frac (27496205997) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G018082F04AtanH0 = N3.frac (1218745548245481779811703703450878067010799931477766075452318992425678612704068056131809901874137903153736133345756699) (((495 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d58d5a437d0ca43a
  have hBridge7 : q11EdgeS002G018082F04AtanP6 = N3.frac (11131491974110066674851266512770651880869966021371433545744623017036879485175561233808562079486999798912736489559882001) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_0bde9f6a2f0dd8af
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (6874051499 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6874051499 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G018082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (6874051499 : Int) * (1218745548245481779811703703450878067010799931477766075452318992425678612704068056131809901874137903153736133345756699 : Int) * (((495 * 2 ^ 418 : Nat) : Int) : Int) = (8377719662816430848491829780450359849401811718163835176134360472909905713750639464650883997560960562506656694875862722050241801 : Int) * 274877906944 * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G018082F04AtanDown * q11EdgeS002G018082F04AtanH0) = N3.frac (8377719662816430848491829780450359849401811718163835176134360472909905713750639464650883997560960562506656694875862722050241801) (((495 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6874051499 : Int) * (11131491974110066674851266512770651880869966021371433545744623017036879485175561233808562079486999798912736489559882001 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (76518449090737773017251294174159602204901359353287368800904710921452263963353414977428035641532168118728794836251104719237169499 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G018082F04AtanDown * q11EdgeS002G018082F04AtanP6) = N3.frac (76518449090737773017251294174159602204901359353287368800904710921452263963353414977428035641532168118728794836251104719237169499) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (76518449090737773017251294174159602204901359353287368800904710921452263963353414977428035641532168118728794836251104719237169499 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (76518449090737773017251294174159602204901359353287368800904710921452263963353414977428035641532168118728794836251104719237169499 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G018082F04AtanDown * q11EdgeS002G018082F04AtanP6) / (13 : Rat)) = N3.frac (76518449090737773017251294174159602204901359353287368800904710921452263963353414977428035641532168118728794836251104719237169499) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((8377719662816430848491829780450359849401811718163835176134360472909905713750639464650883997560960562506656694875862722050241801 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (76518449090737773017251294174159602204901359353287368800904710921452263963353414977428035641532168118728794836251104719237169499 : Int) * ((495 * 2 ^ 418 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (8229033808020958101324836529213100284644227228739042448858989870310971408345766240657199223744304004139671154295049036807713211034726730934033917649163 : Int) * ((495 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G018082F04AtanDown * q11EdgeS002G018082F04AtanH0) - ((q11EdgeS002G018082F04AtanDown * q11EdgeS002G018082F04AtanP6) / (13 : Rat))) = N3.frac (8229033808020958101324836529213100284644227228739042448858989870310971408345766240657199223744304004139671154295049036807713211034726730934033917649163) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((8377719662816430848491829780450359849401811718163835176134360472909905713750639464650883997560960562506656694875862722050241801 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (76518449090737773017251294174159602204901359353287368800904710921452263963353414977428035641532168118728794836251104719237169499 : Int) * ((495 * 2 ^ 418 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (8229033808020958101400589793812930679931306009971460455041842216070725903458661904469436965068023884967324909580165883245254717922615324606078715453173 : Int) * ((495 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G018082F04AtanDown * q11EdgeS002G018082F04AtanH0) + ((q11EdgeS002G018082F04AtanDown * q11EdgeS002G018082F04AtanP6) / (13 : Rat))) = N3.frac (8229033808020958101400589793812930679931306009971460455041842216070725903458661904469436965068023884967324909580165883245254717922615324606078715453173) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((27496205997 : Int) * 274877906944 - (6874051499 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G018082F04AtanUp - q11EdgeS002G018082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((8229033808020958101400589793812930679931306009971460455041842216070725903458661904469436965068023884967324909580165883245254717922615324606078715453173 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 494 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (8229033808320299361614492535616764196971901797399664113027307286017054827089216388886058765810682407293281296420710320143579380642762214940807375380213 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G018082F04AtanDown * q11EdgeS002G018082F04AtanH0) + ((q11EdgeS002G018082F04AtanDown * q11EdgeS002G018082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G018082F04AtanUp - q11EdgeS002G018082F04AtanDown)) = N3.frac (8229033808320299361614492535616764196971901797399664113027307286017054827089216388886058765810682407293281296420710320143579380642762214940807375380213) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G018082F04AtanSeries.lo = N3.frac (8229033808020958101324836529213100284644227228739042448858989870310971408345766240657199223744304004139671154295049036807713211034726730934033917649163) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_25e0ffc087243c47
  have hBridge52 : q11EdgeS002G018082F04AtanSeries.hi = N3.frac (8229033808320299361614492535616764196971901797399664113027307286017054827089216388886058765810682407293281296420710320143579380642762214940807375380213) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d43c03b0716b4d3a
  have hInt53 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (8229033808020958101324836529213100284644227228739042448858989870310971408345766240657199223744304004139671154295049036807713211034726730934033917649163 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (8229033808020958101324836529213100284644227228739042448858989870310971408345766240657199223744304004139671154295049036807713211034726730934033917649163 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G018082F04AtanDown * q11EdgeS002G018082F04AtanH0) - ((q11EdgeS002G018082F04AtanDown * q11EdgeS002G018082F04AtanP6) / (13 : Rat))) = q11EdgeS002G018082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (8229033808320299361614492535616764196971901797399664113027307286017054827089216388886058765810682407293281296420710320143579380642762214940807375380213 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (8229033808320299361614492535616764196971901797399664113027307286017054827089216388886058765810682407293281296420710320143579380642762214940807375380213 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G018082F04AtanDown * q11EdgeS002G018082F04AtanH0) + ((q11EdgeS002G018082F04AtanDown * q11EdgeS002G018082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G018082F04AtanUp - q11EdgeS002G018082F04AtanDown)) = q11EdgeS002G018082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_54a6cce7ac993651 : q11EdgeS002G018082F04AtanShifted.lo = N3.frac (8229033808020958101324836529213100284644227228739042448858989870310971408345766240657199223744304004139671154295049036807713211034726730934033917649163) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G018082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f55f75f2a5ea6bcf : q11EdgeS002G018082F04AtanShifted.hi = N3.frac (8229033808320299361614492535616764196971901797399664113027307286017054827089216388886058765810682407293281296420710320143579380642762214940807375380213) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G018082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F04AtanShifted_exact : atanS q11EdgeS002G018082F04AtanReduced = q11EdgeS002G018082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G018082F04AtanReduced q11EdgeS002G018082F04AtanRatio q11EdgeS002G018082F04AtanIndex q11EdgeS002G018082F04AtanSeries q11EdgeS002G018082F04AtanShifted
    q11EdgeS002G018082F04AtanIndex_exact q11EdgeS002G018082F04AtanRatio_exact q11EdgeS002G018082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082F04AtanSeries.lo = N3.frac (8229033808020958101324836529213100284644227228739042448858989870310971408345766240657199223744304004139671154295049036807713211034726730934033917649163) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_25e0ffc087243c47
  have hBridge5 : q11EdgeS002G018082F04AtanSeries.hi = N3.frac (8229033808320299361614492535616764196971901797399664113027307286017054827089216388886058765810682407293281296420710320143579380642762214940807375380213) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d43c03b0716b4d3a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) + (8229033808020958101324836529213100284644227228739042448858989870310971408345766240657199223744304004139671154295049036807713211034726730934033917649163 : Int) * 1) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (8229033808020958101324836529213100284644227228739042448858989870310971408345766240657199223744304004139671154295049036807713211034726730934033917649163 : Int) * 1 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G018082F04AtanSeries.lo) = N3.frac (8229033808020958101324836529213100284644227228739042448858989870310971408345766240657199223744304004139671154295049036807713211034726730934033917649163) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) + (8229033808320299361614492535616764196971901797399664113027307286017054827089216388886058765810682407293281296420710320143579380642762214940807375380213 : Int) * 1) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (8229033808320299361614492535616764196971901797399664113027307286017054827089216388886058765810682407293281296420710320143579380642762214940807375380213 : Int) * 1 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G018082F04AtanSeries.hi) = N3.frac (8229033808320299361614492535616764196971901797399664113027307286017054827089216388886058765810682407293281296420710320143579380642762214940807375380213) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G018082F04AtanShifted.lo = N3.frac (8229033808020958101324836529213100284644227228739042448858989870310971408345766240657199223744304004139671154295049036807713211034726730934033917649163) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_54a6cce7ac993651
  have hBridge17 : q11EdgeS002G018082F04AtanShifted.hi = N3.frac (8229033808320299361614492535616764196971901797399664113027307286017054827089216388886058765810682407293281296420710320143579380642762214940807375380213) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f55f75f2a5ea6bcf
  have hInt18 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (8229033808020958101324836529213100284644227228739042448858989870310971408345766240657199223744304004139671154295049036807713211034726730934033917649163 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (8229033808020958101324836529213100284644227228739042448858989870310971408345766240657199223744304004139671154295049036807713211034726730934033917649163 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G018082F04AtanSeries.lo) = q11EdgeS002G018082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (8229033808320299361614492535616764196971901797399664113027307286017054827089216388886058765810682407293281296420710320143579380642762214940807375380213 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (8229033808320299361614492535616764196971901797399664113027307286017054827089216388886058765810682407293281296420710320143579380642762214940807375380213 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G018082F04AtanSeries.hi) = q11EdgeS002G018082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G018082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0292f59803c94954 : q11EdgeS002G018082F04AtanPositive.lo = N3.frac (9703939413959531919689110075690817586398589446463083201486791440529079564099271279737996422815139285002409485373414104354295074602082945694989647848938789428764121759) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G018082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b830ed9ebb7e88b9 : q11EdgeS002G018082F04AtanPositive.hi = N3.frac (9703939413965241401156076742633322485619248449389941802231200635843911580448469415249615309879467663919746028074130447396497432227066291042976783057828948118230492513) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G018082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082F04AtanPositive_exact : atanP q11EdgeS002G018082F04AtanMagnitude = q11EdgeS002G018082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G018082F04AtanMagnitude q11EdgeS002G018082F04AtanReduced q11EdgeS002G018082F04AtanShifted q11EdgeS002G018082F04AtanPositive
    q11EdgeS002G018082F04AtanReduced_exact q11EdgeS002G018082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082F04AtanMagnitude = N3.frac (541509501783921378821) (13541882081250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13541882081250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13541882081249999999 rfl
  have hInt7 : (1 : Int) * 13541882081250000000 < (541509501783921378821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 527967619702671378820 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G018082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G018082F04AtanShifted.lo = N3.frac (8229033808020958101324836529213100284644227228739042448858989870310971408345766240657199223744304004139671154295049036807713211034726730934033917649163) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_54a6cce7ac993651
  have hBridge24 : q11EdgeS002G018082F04AtanShifted.hi = N3.frac (8229033808320299361614492535616764196971901797399664113027307286017054827089216388886058765810682407293281296420710320143579380642762214940807375380213) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f55f75f2a5ea6bcf
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) - (8229033808320299361614492535616764196971901797399664113027307286017054827089216388886058765810682407293281296420710320143579380642762214940807375380213 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) = (9703939413959531919689110075690817586398589446463083201486791440529079564099271279737996422815139285002409485373414104354295074602082945694989647848938789428764121759 : Int) * 100000000000000000000 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G018082F04AtanShifted.hi) = N3.frac (9703939413959531919689110075690817586398589446463083201486791440529079564099271279737996422815139285002409485373414104354295074602082945694989647848938789428764121759) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) - (8229033808020958101324836529213100284644227228739042448858989870310971408345766240657199223744304004139671154295049036807713211034726730934033917649163 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) = (9703939413965241401156076742633322485619248449389941802231200635843911580448469415249615309879467663919746028074130447396497432227066291042976783057828948118230492513 : Int) * 200000000000000000000 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G018082F04AtanShifted.lo) = N3.frac (9703939413965241401156076742633322485619248449389941802231200635843911580448469415249615309879467663919746028074130447396497432227066291042976783057828948118230492513) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G018082F04AtanPositive.lo = N3.frac (9703939413959531919689110075690817586398589446463083201486791440529079564099271279737996422815139285002409485373414104354295074602082945694989647848938789428764121759) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0292f59803c94954
  have hBridge46 : q11EdgeS002G018082F04AtanPositive.hi = N3.frac (9703939413965241401156076742633322485619248449389941802231200635843911580448469415249615309879467663919746028074130447396497432227066291042976783057828948118230492513) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b830ed9ebb7e88b9
  have hInt47 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (9703939413959531919689110075690817586398589446463083201486791440529079564099271279737996422815139285002409485373414104354295074602082945694989647848938789428764121759 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) = (9703939413959531919689110075690817586398589446463083201486791440529079564099271279737996422815139285002409485373414104354295074602082945694989647848938789428764121759 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G018082F04AtanShifted.hi) = q11EdgeS002G018082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (9703939413965241401156076742633322485619248449389941802231200635843911580448469415249615309879467663919746028074130447396497432227066291042976783057828948118230492513 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) = (9703939413965241401156076742633322485619248449389941802231200635843911580448469415249615309879467663919746028074130447396497432227066291042976783057828948118230492513 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G018082F04AtanShifted.lo) = q11EdgeS002G018082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G018082F04AtanValue_exact : atanI q11EdgeS002G018082F04AtanArgument = q11EdgeS002G018082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G018082F04AtanArgument q11EdgeS002G018082F04AtanMagnitude q11EdgeS002G018082F04AtanPositive q11EdgeS002G018082F04AtanValue
    q11EdgeS002G018082F04AtanMagnitude_exact q11EdgeS002G018082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082F04AtanArgument = N3.frac (541509501783921378821) (13541882081250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13541882081250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13541882081249999999 rfl
  have hInt7 : (0 : Int) * 13541882081250000000 ≤ (541509501783921378821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 541509501783921378821 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G018082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G018082F04AtanPositive.lo = N3.frac (9703939413959531919689110075690817586398589446463083201486791440529079564099271279737996422815139285002409485373414104354295074602082945694989647848938789428764121759) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0292f59803c94954
  have hBridge10 : q11EdgeS002G018082F04AtanPositive.hi = N3.frac (9703939413965241401156076742633322485619248449389941802231200635843911580448469415249615309879467663919746028074130447396497432227066291042976783057828948118230492513) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b830ed9ebb7e88b9
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1699618349916 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) ≤ (9703939413959531919689110075690817586398589446463083201486791440529079564099271279737996422815139285002409485373414104354295074602082945694989647848938789428764121759 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1513050789258434773861421746962675594110438685028714324187967042302628800393815749684815137903769887266938858654510978381695124008295444277928986207340711185150377984 rfl
  have hInt13 : (9703939413959531919689110075690817586398589446463083201486791440529079564099271279737996422815139285002409485373414104354295074602082945694989647848938789428764121759 : Int) * 1099511627776 < ((1699618349916 : Int)+1) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4764590436142630853932508932324519773855882892486626099492868906194017180639056677025862916225470998487275610647442652347119789584273341955188914592659288814849622015 rfl
  have hBridge14 : (rdn q11EdgeS002G018082F04AtanPositive.lo) = N3.frac (1699618349916) 1099511627776 := root129_rdn_cert (1699618349916 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1699618349918 : Int)-1) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) < (9703939413965241401156076742633322485619248449389941802231200635843911580448469415249615309879467663919746028074130447396497432227066291042976783057828948118230492513 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1513050825358793489154301812637094341683565482184413572540394185913069628085256400019343011366551612785481928930483443883203618871018856678631252449460923726810841087 rfl
  have hInt17 : (9703939413965241401156076742633322485619248449389941802231200635843911580448469415249615309879467663919746028074130447396497432227066291042976783057828948118230492513 : Int) * 1099511627776 ≤ (1699618349918 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4764590400042272138639628866650101026282756095330926851140441762583576352947616026691335042762689272968732540371470186845611294721549929554486648350539076273189158912 rfl
  have hBridge18 : (rup q11EdgeS002G018082F04AtanPositive.hi) = N3.frac (1699618349918) 1099511627776 := root129_rup_cert (1699618349918 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G018082F04AtanValue.lo = N3.frac (424904587479) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G018082F04AtanValue.hi = N3.frac (849809174959) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1699618349916 : Int) * 274877906944 = (424904587479 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G018082F04AtanPositive.lo) = q11EdgeS002G018082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1699618349918 : Int) * 549755813888 = (849809174959 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G018082F04AtanPositive.hi) = q11EdgeS002G018082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G018082F04 : EV := ⟨⟨((7345070750465 : Rat) / 1099511627776), ((7345070750721 : Rat) / 1099511627776)⟩, ⟨((1061386104589 : Rat) / 549755813888), ((2122772209215 : Rat) / 1099511627776)⟩, ⟨((424904587479 : Rat) / 274877906944), ((849809174959 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G018082F04AtU_exact : edge q11EdgeS002G018082F04U q11EdgeS002G018082Y = q11EdgeS002G018082F04 := by
  refine q11Edge082_exact q11EdgeS002G018082F04U q11EdgeS002G018082Y q11EdgeS002G018082F04LogArgument q11EdgeS002G018082F04AtanArgument q11EdgeS002G018082F04LogValue q11EdgeS002G018082F04AtanValue q11EdgeS002G018082F04
    q11EdgeS002G018082F04LogArgument_exact q11EdgeS002G018082F04AtanArgument_exact q11EdgeS002G018082F04LogValue_exact q11EdgeS002G018082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082F04U = N3.frac (541509501783921378821) (78572607196634645000) := rfl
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
  have hInt18 : (0 : Int) * 78572607196634645000 ≤ (541509501783921378821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 541509501783921378821 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G018082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15714521439326929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15714521439326928 rfl
  have hInt22 : (0 : Int) * 15714521439326929 ≤ (2708376416250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2708376416250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G018082F04LogValue.lo = N3.frac (1061386104589) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G018082F04LogValue.hi = N3.frac (2122772209215) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1061386104589 : Int) * (549755813888 : Int) = (1061386104589 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F04LogValue.lo) = N3.frac (1061386104589) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2122772209215 : Int) * (1099511627776 : Int) = (2122772209215 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F04LogValue.hi) = N3.frac (2122772209215) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G018082F04AtanValue.lo = N3.frac (424904587479) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G018082F04AtanValue.hi = N3.frac (849809174959) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1061386104589 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (511630290701 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F04LogValue.lo) - (1 : Rat)) = N3.frac (511630290701) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (43195747618688005316552949760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (541509501783921378821 : Int) * (511630290701 : Int) * (43195747618688005316552949760000 : Int) = (277052663815061373133916974643521 : Int) * 78572607196634645000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G018082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F04LogValue.lo) - (1 : Rat))) = N3.frac (277052663815061373133916974643521) (43195747618688005316552949760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (269973422616800033228455936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2708376416250000 : Int) * (424904587479 : Int) * (269973422616800033228455936 : Int) = (71925097742784915133359375 : Int) * 15714521439326929 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G018082Y * q11EdgeS002G018082F04AtanValue.lo) = N3.frac (71925097742784915133359375) (269973422616800033228455936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (43195747618688005316552949760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (269973422616800033228455936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (43195747618688005316552949760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((277052663815061373133916974643521 : Int) * 269973422616800033228455936 + (71925097742784915133359375 : Int) * 43195747618688005316552949760000) * (43195747618688005316552949760000 : Int) = (288560679453906959555254474643521 : Int) * 43195747618688005316552949760000 * 269973422616800033228455936 := rfl
  have hBridge57 : ((q11EdgeS002G018082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082F04AtanValue.lo)) = N3.frac (288560679453906959555254474643521) (43195747618688005316552949760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2122772209215 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1023260581439 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F04LogValue.hi) - (1 : Rat)) = N3.frac (1023260581439) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (86391495237376010633105899520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (541509501783921378821 : Int) * (1023260581439 : Int) * (86391495237376010633105899520000 : Int) = (554105327650158597833839040303419 : Int) * 78572607196634645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G018082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F04LogValue.hi) - (1 : Rat))) = N3.frac (554105327650158597833839040303419) (86391495237376010633105899520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (539946845233600066456911872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2708376416250000 : Int) * (849809174959 : Int) * (539946845233600066456911872 : Int) = (143850195485739103792734375 : Int) * 15714521439326929 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G018082Y * q11EdgeS002G018082F04AtanValue.hi) = N3.frac (143850195485739103792734375) (539946845233600066456911872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (86391495237376010633105899520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (539946845233600066456911872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (86391495237376010633105899520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((554105327650158597833839040303419 : Int) * 539946845233600066456911872 + (143850195485739103792734375 : Int) * 86391495237376010633105899520000) * (86391495237376010633105899520000 : Int) = (577121358927876854440676540303419 : Int) * 86391495237376010633105899520000 * 539946845233600066456911872 := rfl
  have hBridge77 : ((q11EdgeS002G018082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082F04AtanValue.hi)) = N3.frac (577121358927876854440676540303419) (86391495237376010633105899520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (43195747618688005316552949760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7345070750465 : Int) * 43195747618688005316552949760000 ≤ (288560679453906959555254474643521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20355994305359848612850403639296 rfl
  have hInt80 : (288560679453906959555254474643521 : Int) * 1099511627776 < ((7345070750465 : Int)+1) * 43195747618688005316552949760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22839753313328156703702546120703 rfl
  have hBridge81 : (rdn ((q11EdgeS002G018082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082F04AtanValue.lo))) = N3.frac (7345070750465) 1099511627776 := root129_rdn_cert (7345070750465 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (86391495237376010633105899520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7345070750721 : Int)-1) * 86391495237376010633105899520000 < (577121358927876854440676540303419 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70311385917024983081005973766143 rfl
  have hInt84 : (577121358927876854440676540303419 : Int) * 1099511627776 ≤ (7345070750721 : Int) * 86391495237376010633105899520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16080109320351027552099925753856 rfl
  have hBridge85 : (rup ((q11EdgeS002G018082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082F04AtanValue.hi))) = N3.frac (7345070750721) 1099511627776 := root129_rup_cert (7345070750721 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G018082F04.g.lo = N3.frac (7345070750465) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7345070750465 : Int) * 1099511627776 = (7345070750465 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G018082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082F04AtanValue.lo))) = q11EdgeS002G018082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G018082F04.g.hi = N3.frac (7345070750721) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7345070750721 : Int) * 1099511627776 = (7345070750721 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G018082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082F04AtanValue.hi))) = q11EdgeS002G018082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G018082F04.l.lo = N3.frac (1061386104589) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1061386104589 : Int) * 549755813888 = (1061386104589 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F04LogValue.lo) = q11EdgeS002G018082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G018082F04.l.hi = N3.frac (2122772209215) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2122772209215 : Int) * 1099511627776 = (2122772209215 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082F04LogValue.hi) = q11EdgeS002G018082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G018082F04.a.lo = N3.frac (424904587479) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (424904587479 : Int) * 274877906944 = (424904587479 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G018082F04AtanValue.lo = q11EdgeS002G018082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G018082F04.a.hi = N3.frac (849809174959) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (849809174959 : Int) * 549755813888 = (849809174959 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G018082F04AtanValue.hi = q11EdgeS002G018082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G018082F04_exact : edge (q11EdgeS002G018082X + frequencyEdge 4) q11EdgeS002G018082Y = q11EdgeS002G018082F04 := by
  rw [q11EdgeS002G018082F04U_exact]
  exact q11EdgeS002G018082F04AtU_exact

end Li2Lean.P0.Q11Data
end
