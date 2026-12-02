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
def q11EdgeS002G018082E2U : Rat := ((30787555005796186321 : Rat) / 78572607196634645000)
def q11EdgeS002G018082E2LogArgument : Rat := ((1131256113537405641931228585867747515041 : Rat) / 6173654601676642407004213614276025000000)
def q11EdgeS002G018082E2AtanArgument : Rat := ((30787555005796186321 : Rat) / 13541882081250000000)
theorem q11EdgeS002G018082E2U_exact : q11EdgeS002G018082X - 2 = q11EdgeS002G018082E2U := by
  have hBridge1 : q11EdgeS002G018082X = N3.frac (187932769399065476321) (78572607196634645000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187932769399065476321 : Int) * 1 - (2 : Int) * 78572607196634645000) * (78572607196634645000 : Int) = (30787555005796186321 : Int) * 78572607196634645000 * 1 := rfl
  have hBridge7 : (q11EdgeS002G018082X - (2 : Rat)) = N3.frac (30787555005796186321) (78572607196634645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G018082E2U = N3.frac (30787555005796186321) (78572607196634645000) := rfl
  have hInt9 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (30787555005796186321 : Int) * 78572607196634645000 = (30787555005796186321 : Int) * 78572607196634645000 := rfl
  have hBridge12 : (q11EdgeS002G018082X - (2 : Rat)) = q11EdgeS002G018082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G018082E2LogArgument_exact : q11EdgeS002G018082E2U ^ 2 + q11EdgeS002G018082Y ^ 2 = q11EdgeS002G018082E2LogArgument := by
  have hBridge1 : q11EdgeS002G018082E2U = N3.frac (30787555005796186321) (78572607196634645000) := rfl
  have hInt2 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30787555005796186321 : Int) * (30787555005796186321 : Int) * (6173654601676642407004213614276025000000 : Int) = (947873543234925810329666085867747515041 : Int) * 78572607196634645000 * 78572607196634645000 := rfl
  have hBridge6 : (q11EdgeS002G018082E2U * q11EdgeS002G018082E2U) = N3.frac (947873543234925810329666085867747515041) (6173654601676642407004213614276025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082E2U ^ 2) = (q11EdgeS002G018082E2U * q11EdgeS002G018082E2U) := pow_two q11EdgeS002G018082E2U
  have hBridge8 : (q11EdgeS002G018082E2U ^ 2) = N3.frac (947873543234925810329666085867747515041) (6173654601676642407004213614276025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((947873543234925810329666085867747515041 : Int) * 246946184067065696280168544571041 + (7335302812099193264062500000000 : Int) * 6173654601676642407004213614276025000000) * (6173654601676642407004213614276025000000 : Int) = (1131256113537405641931228585867747515041 : Int) * 6173654601676642407004213614276025000000 * 246946184067065696280168544571041 := rfl
  have hBridge21 : ((q11EdgeS002G018082E2U ^ 2) + (q11EdgeS002G018082Y ^ 2)) = N3.frac (1131256113537405641931228585867747515041) (6173654601676642407004213614276025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G018082E2LogArgument = N3.frac (1131256113537405641931228585867747515041) (6173654601676642407004213614276025000000) := rfl
  have hInt23 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1131256113537405641931228585867747515041 : Int) * 6173654601676642407004213614276025000000 = (1131256113537405641931228585867747515041 : Int) * 6173654601676642407004213614276025000000 := rfl
  have hBridge26 : ((q11EdgeS002G018082E2U ^ 2) + (q11EdgeS002G018082Y ^ 2)) = q11EdgeS002G018082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G018082E2AtanArgument_exact : q11EdgeS002G018082E2U / q11EdgeS002G018082Y = q11EdgeS002G018082E2AtanArgument := by
  have hBridge1 : q11EdgeS002G018082E2U = N3.frac (30787555005796186321) (78572607196634645000) := rfl
  have hBridge2 : q11EdgeS002G018082Y = N3.frac (2708376416250000) (15714521439326929) := rfl
  have hInt3 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13541882081250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2708376416250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30787555005796186321 : Int) * 15714521439326929 * (13541882081250000000 : Int) = (30787555005796186321 : Int) * 78572607196634645000 * (2708376416250000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G018082E2U / q11EdgeS002G018082Y) = N3.frac (30787555005796186321) (13541882081250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G018082E2AtanArgument = N3.frac (30787555005796186321) (13541882081250000000) := rfl
  have hInt10 : (13541882081250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (13541882081250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (30787555005796186321 : Int) * 13541882081250000000 = (30787555005796186321 : Int) * 13541882081250000000 := rfl
  have hBridge13 : (q11EdgeS002G018082E2U / q11EdgeS002G018082Y) = q11EdgeS002G018082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G018082E2LogK : Int := -2
def q11EdgeS002G018082E2LogDown : Rat := ((402947469879 : Rat) / 549755813888)
def q11EdgeS002G018082E2LogUp : Rat := ((805894939759 : Rat) / 1099511627776)
def q11EdgeS002G018082E2LogY : Rat := ((-146808344009 : Rat) / 952703283767)
theorem q11EdgeS002G018082E2LogK_exact : logRed q11EdgeS002G018082E2LogArgument = q11EdgeS002G018082E2LogK := by
  have hBridge1 : q11EdgeS002G018082E2LogArgument = N3.frac (1131256113537405641931228585867747515041) (6173654601676642407004213614276025000000) := rfl
  have hInt2 : (6173654601676642407004213614276025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1828114213783380732832023603471522217439 : Int) * 1131256113537405641931228585867747515041 + (334982358751562093565023771422917771453 : Int) * 6173654601676642407004213614276025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G018082E2LogArgument.num = (1131256113537405641931228585867747515041 : Int) ∧ q11EdgeS002G018082E2LogArgument.den = (6173654601676642407004213614276025000000 : Nat) := N3.canonical hInt2 (-1828114213783380732832023603471522217439) (334982358751562093565023771422917771453) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 1131256113537405641931228585867747515041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1131256113537405641931228585867747515041 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1131256113537405641931228585867747515041 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6173654601676642407004213614276025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6173654601676642407004213614276025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6173654601676642407004213614276025000000 = 132 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (771706825209580300875526701784503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1131256113537405641931228585867747515041 : Int) * 8 * (771706825209580300875526701784503125000 : Int) = (1131256113537405641931228585867747515041 : Int) * 6173654601676642407004213614276025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G018082E2LogArgument / pow2z (-3 : Int)) = N3.frac (1131256113537405641931228585867747515041) (771706825209580300875526701784503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : 0 < (771706825209580300875526701784503125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 771706825209580300875526701784503124999 rfl
  have hInt42 : (4 : Int) * 771706825209580300875526701784503125000 < (1131256113537405641931228585867747515041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 306941039773895722291578950465230045122 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G018082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (129 : Int) - 132 = -3 := rfl
  have he : (Nat.log2 q11EdgeS002G018082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G018082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1131256113537405641931228585867747515041 : Int) - (Nat.log2 6173654601676642407004213614276025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS002G018082E2LogArgument (-3) he hBridge43
theorem q11EdgeS002G018082E2LogDown_exact : rdn (q11EdgeS002G018082E2LogArgument / pow2z q11EdgeS002G018082E2LogK) = q11EdgeS002G018082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS002G018082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G018082E2LogK]
  have hBridge9 : pow2z q11EdgeS002G018082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS002G018082E2LogArgument = N3.frac (1131256113537405641931228585867747515041) (6173654601676642407004213614276025000000) := rfl
  have hInt11 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1543413650419160601751053403569006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1131256113537405641931228585867747515041 : Int) * 4 * (1543413650419160601751053403569006250000 : Int) = (1131256113537405641931228585867747515041 : Int) * 6173654601676642407004213614276025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS002G018082E2LogArgument / pow2z q11EdgeS002G018082E2LogK) = N3.frac (1131256113537405641931228585867747515041) (1543413650419160601751053403569006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (1543413650419160601751053403569006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (805894939758 : Int) * 1543413650419160601751053403569006250000 ≤ (1131256113537405641931228585867747515041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 840042226719130712704505681633465878816 rfl
  have hInt19 : (1131256113537405641931228585867747515041 : Int) * 1099511627776 < ((805894939758 : Int)+1) * 1543413650419160601751053403569006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 703371423700029889046547721935540371183 rfl
  have hBridge20 : (rdn (q11EdgeS002G018082E2LogArgument / pow2z q11EdgeS002G018082E2LogK)) = N3.frac (805894939758) 1099511627776 := root129_rdn_cert (805894939758 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS002G018082E2LogDown = N3.frac (402947469879) (549755813888) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (805894939758 : Int) * 549755813888 = (402947469879 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS002G018082E2LogArgument / pow2z q11EdgeS002G018082E2LogK)) = q11EdgeS002G018082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS002G018082E2LogUp_exact : rup (q11EdgeS002G018082E2LogArgument / pow2z q11EdgeS002G018082E2LogK) = q11EdgeS002G018082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS002G018082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G018082E2LogK]
  have hBridge16 : pow2z q11EdgeS002G018082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS002G018082E2LogArgument = N3.frac (1131256113537405641931228585867747515041) (6173654601676642407004213614276025000000) := rfl
  have hInt18 : (6173654601676642407004213614276025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1543413650419160601751053403569006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1131256113537405641931228585867747515041 : Int) * 4 * (1543413650419160601751053403569006250000 : Int) = (1131256113537405641931228585867747515041 : Int) * 6173654601676642407004213614276025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G018082E2LogArgument / pow2z q11EdgeS002G018082E2LogK) = N3.frac (1131256113537405641931228585867747515041) (1543413650419160601751053403569006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (1543413650419160601751053403569006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((805894939759 : Int)-1) * 1543413650419160601751053403569006250000 < (1131256113537405641931228585867747515041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840042226719130712704505681633465878815 rfl
  have hInt26 : (1131256113537405641931228585867747515041 : Int) * 1099511627776 ≤ (805894939759 : Int) * 1543413650419160601751053403569006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 703371423700029889046547721935540371184 rfl
  have hBridge27 : (rup (q11EdgeS002G018082E2LogArgument / pow2z q11EdgeS002G018082E2LogK)) = N3.frac (805894939759) 1099511627776 := root129_rup_cert (805894939759 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS002G018082E2LogUp = N3.frac (805894939759) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (805894939759 : Int) * 1099511627776 = (805894939759 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS002G018082E2LogArgument / pow2z q11EdgeS002G018082E2LogK)) = q11EdgeS002G018082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS002G018082E2LogY_exact : logCoordinate q11EdgeS002G018082E2LogDown = q11EdgeS002G018082E2LogY := by
  have hBridge1 : q11EdgeS002G018082E2LogDown = N3.frac (402947469879) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((402947469879 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-146808344009 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G018082E2LogDown - (1 : Rat)) = N3.frac (-146808344009) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((402947469879 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (952703283767 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G018082E2LogDown + (1 : Rat)) = N3.frac (952703283767) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (952703283767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (952703283767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-146808344009 : Int) * 549755813888 * (952703283767 : Int) = (-146808344009 : Int) * 549755813888 * (952703283767 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G018082E2LogDown - (1 : Rat)) / (q11EdgeS002G018082E2LogDown + (1 : Rat))) = N3.frac (-146808344009) (952703283767) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G018082E2LogDown = ((q11EdgeS002G018082E2LogDown - (1 : Rat)) / (q11EdgeS002G018082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G018082E2LogDown = N3.frac (-146808344009) (952703283767) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G018082E2LogY = N3.frac (-146808344009) (952703283767) := rfl
  have hInt23 : (952703283767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (952703283767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-146808344009 : Int) * 952703283767 = (-146808344009 : Int) * 952703283767 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G018082E2LogDown = q11EdgeS002G018082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G018082E2LogH0 : Rat := ((2151559235392343113687612021600787416531819300018814861678692168241506881554317550345808208320508102214624251501044459281452 : Rat) / 2134419895168048995277678847263117810569254355890758406529194336667800034824776326944512210922146093190109333511971870805785)
def q11EdgeS002G018082E2LogH1 : Rat := ((795229752162966613883171051837553756500069824143160958596054347871858022068471401192236381647283107 : Rat) / 2351605872654554690231689374807629245528532066172139306225877412916093909580596737229140376000933065)
def q11EdgeS002G018082E2LogH2 : Rat := ((527132715821481538124630046777566325773903155038267081662910709192582103392 : Rat) / 2590891414019542294238621054890379040323155369090849811514891716357076126585)
def q11EdgeS002G018082E2LogH3 : Rat := ((83093414987248094759658390565433957300058519502415 : Rat) / 570905048103378816205024138890067452975534201220053)
def q11EdgeS002G018082E2LogH4 : Rat := ((10178053224740658158541908 : Rat) / 89856711143142067645318611)
def q11EdgeS002G018082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G018082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G018082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G018082E2LogP1 : Rat := ((21552689870664886192081 : Rat) / 907643546900424925710289)
def q11EdgeS002G018082E2LogP2 : Rat := ((464518440661060788693976159487359972427110561 : Rat) / 823816808229983861767711600129967464611160463521)
def q11EdgeS002G018082E2LogP3 : Rat := ((10011621890772692861101407166773528056677812614553479766232869667441 : Rat) / 747732009818049724166990203431566822604085243604862860466058215398867569)
def q11EdgeS002G018082E2LogP4 : Rat := ((215777381714183453055592252353221106390027451767963324703708067906384364282152015317734721 : Rat) / 678674133522238005838871392440874241133775488072767476544264765632350334655294873659203571717441)
def q11EdgeS002G018082E2LogP5 : Rat := ((4650582989189872345658035520554144558231876121543599867672186652754315411241281228294943953180564891952608944401 : Rat) / 615994197739696679733817849137984938115224922334995211119536605098932188982619430575616799688931051425716979368534450449)
def q11EdgeS002G018082E2LogP6 : Rat := ((100232572883798989625496209258942546838180065378192833707997312995400437039789336259113824929325166945040181855689713279626081935488481 : Rat) / 559103158506540009095764223800097064250678453895610879074098716836865820013572001880030025866701312878316161090888951233951919618154007599969761)
theorem q11EdgeS002G018082E2LogH6_exact : hsum (q11EdgeS002G018082E2LogY ^ 2) 6 0 = q11EdgeS002G018082E2LogH6 := by
  have hBridge1 : q11EdgeS002G018082E2LogY = N3.frac (-146808344009) (952703283767) := rfl
  have hInt2 : (952703283767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (952703283767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (907643546900424925710289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-146808344009 : Int) * (-146808344009 : Int) * (907643546900424925710289 : Int) = (21552689870664886192081 : Int) * 952703283767 * 952703283767 := rfl
  have hBridge6 : (q11EdgeS002G018082E2LogY * q11EdgeS002G018082E2LogY) = N3.frac (21552689870664886192081) (907643546900424925710289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082E2LogY ^ 2) = (q11EdgeS002G018082E2LogY * q11EdgeS002G018082E2LogY) := pow_two q11EdgeS002G018082E2LogY
  have hBridge8 : (q11EdgeS002G018082E2LogY ^ 2) = N3.frac (21552689870664886192081) (907643546900424925710289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G018082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G018082E2LogH5_exact : hsum (q11EdgeS002G018082E2LogY ^ 2) 5 1 = q11EdgeS002G018082E2LogH5 := by
  have hBridge1 : q11EdgeS002G018082E2LogY = N3.frac (-146808344009) (952703283767) := rfl
  have hInt2 : (952703283767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (952703283767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (907643546900424925710289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-146808344009 : Int) * (-146808344009 : Int) * (907643546900424925710289 : Int) = (21552689870664886192081 : Int) * 952703283767 * 952703283767 := rfl
  have hBridge6 : (q11EdgeS002G018082E2LogY * q11EdgeS002G018082E2LogY) = N3.frac (21552689870664886192081) (907643546900424925710289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082E2LogY ^ 2) = (q11EdgeS002G018082E2LogY * q11EdgeS002G018082E2LogY) := pow_two q11EdgeS002G018082E2LogY
  have hBridge8 : (q11EdgeS002G018082E2LogY ^ 2) = N3.frac (21552689870664886192081) (907643546900424925710289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (907643546900424925710289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21552689870664886192081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 907643546900424925710289 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G018082E2LogY ^ 2) * q11EdgeS002G018082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G018082E2LogY ^ 2) * q11EdgeS002G018082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G018082E2LogY ^ 2) * q11EdgeS002G018082E2LogH6)) = q11EdgeS002G018082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082E2LogY ^ 2) 5 0 q11EdgeS002G018082E2LogH6 q11EdgeS002G018082E2LogH5 q11EdgeS002G018082E2LogH6_exact hBridge32
theorem q11EdgeS002G018082E2LogH4_exact : hsum (q11EdgeS002G018082E2LogY ^ 2) 4 2 = q11EdgeS002G018082E2LogH4 := by
  have hBridge1 : q11EdgeS002G018082E2LogY = N3.frac (-146808344009) (952703283767) := rfl
  have hInt2 : (952703283767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (952703283767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (907643546900424925710289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-146808344009 : Int) * (-146808344009 : Int) * (907643546900424925710289 : Int) = (21552689870664886192081 : Int) * 952703283767 * 952703283767 := rfl
  have hBridge6 : (q11EdgeS002G018082E2LogY * q11EdgeS002G018082E2LogY) = N3.frac (21552689870664886192081) (907643546900424925710289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082E2LogY ^ 2) = (q11EdgeS002G018082E2LogY * q11EdgeS002G018082E2LogY) := pow_two q11EdgeS002G018082E2LogY
  have hBridge8 : (q11EdgeS002G018082E2LogY ^ 2) = N3.frac (21552689870664886192081) (907643546900424925710289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082E2LogH4 = N3.frac (10178053224740658158541908) (89856711143142067645318611) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (907643546900424925710289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9984079015904674182813179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21552689870664886192081 : Int) * (1 : Int) * (9984079015904674182813179 : Int) = (21552689870664886192081 : Int) * 907643546900424925710289 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G018082E2LogY ^ 2) * q11EdgeS002G018082E2LogH5) = N3.frac (21552689870664886192081) (9984079015904674182813179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9984079015904674182813179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (89856711143142067645318611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9984079015904674182813179 + (21552689870664886192081 : Int) * 9) * (89856711143142067645318611 : Int) = (10178053224740658158541908 : Int) * 9 * 9984079015904674182813179 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G018082E2LogY ^ 2) * q11EdgeS002G018082E2LogH5)) = N3.frac (10178053224740658158541908) (89856711143142067645318611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (89856711143142067645318611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (89856711143142067645318611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10178053224740658158541908 : Int) * 89856711143142067645318611 = (10178053224740658158541908 : Int) * 89856711143142067645318611 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G018082E2LogY ^ 2) * q11EdgeS002G018082E2LogH5)) = q11EdgeS002G018082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082E2LogY ^ 2) 4 1 q11EdgeS002G018082E2LogH5 q11EdgeS002G018082E2LogH4 q11EdgeS002G018082E2LogH5_exact hBridge32
theorem q11EdgeS002G018082E2LogH3_exact : hsum (q11EdgeS002G018082E2LogY ^ 2) 3 3 = q11EdgeS002G018082E2LogH3 := by
  have hBridge1 : q11EdgeS002G018082E2LogY = N3.frac (-146808344009) (952703283767) := rfl
  have hInt2 : (952703283767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (952703283767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (907643546900424925710289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-146808344009 : Int) * (-146808344009 : Int) * (907643546900424925710289 : Int) = (21552689870664886192081 : Int) * 952703283767 * 952703283767 := rfl
  have hBridge6 : (q11EdgeS002G018082E2LogY * q11EdgeS002G018082E2LogY) = N3.frac (21552689870664886192081) (907643546900424925710289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082E2LogY ^ 2) = (q11EdgeS002G018082E2LogY * q11EdgeS002G018082E2LogY) := pow_two q11EdgeS002G018082E2LogY
  have hBridge8 : (q11EdgeS002G018082E2LogY ^ 2) = N3.frac (21552689870664886192081) (907643546900424925710289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082E2LogH3 = N3.frac (83093414987248094759658390565433957300058519502415) (570905048103378816205024138890067452975534201220053) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082E2LogH4 = N3.frac (10178053224740658158541908) (89856711143142067645318611) := rfl
  have hInt19 : (907643546900424925710289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (89856711143142067645318611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (81557864014768402315003448412866778996504885888579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21552689870664886192081 : Int) * (10178053224740658158541908 : Int) * (81557864014768402315003448412866778996504885888579 : Int) = (219364424639956063522134593223882614793376230548 : Int) * 907643546900424925710289 * 89856711143142067645318611 := rfl
  have hBridge23 : ((q11EdgeS002G018082E2LogY ^ 2) * q11EdgeS002G018082E2LogH4) = N3.frac (219364424639956063522134593223882614793376230548) (81557864014768402315003448412866778996504885888579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (81557864014768402315003448412866778996504885888579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (570905048103378816205024138890067452975534201220053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 81557864014768402315003448412866778996504885888579 + (219364424639956063522134593223882614793376230548 : Int) * 7) * (570905048103378816205024138890067452975534201220053 : Int) = (83093414987248094759658390565433957300058519502415 : Int) * 7 * 81557864014768402315003448412866778996504885888579 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G018082E2LogY ^ 2) * q11EdgeS002G018082E2LogH4)) = N3.frac (83093414987248094759658390565433957300058519502415) (570905048103378816205024138890067452975534201220053) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (570905048103378816205024138890067452975534201220053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (570905048103378816205024138890067452975534201220053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (83093414987248094759658390565433957300058519502415 : Int) * 570905048103378816205024138890067452975534201220053 = (83093414987248094759658390565433957300058519502415 : Int) * 570905048103378816205024138890067452975534201220053 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G018082E2LogY ^ 2) * q11EdgeS002G018082E2LogH4)) = q11EdgeS002G018082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082E2LogY ^ 2) 3 2 q11EdgeS002G018082E2LogH4 q11EdgeS002G018082E2LogH3 q11EdgeS002G018082E2LogH4_exact hBridge32
theorem q11EdgeS002G018082E2LogH2_exact : hsum (q11EdgeS002G018082E2LogY ^ 2) 2 4 = q11EdgeS002G018082E2LogH2 := by
  have hBridge1 : q11EdgeS002G018082E2LogY = N3.frac (-146808344009) (952703283767) := rfl
  have hInt2 : (952703283767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (952703283767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (907643546900424925710289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-146808344009 : Int) * (-146808344009 : Int) * (907643546900424925710289 : Int) = (21552689870664886192081 : Int) * 952703283767 * 952703283767 := rfl
  have hBridge6 : (q11EdgeS002G018082E2LogY * q11EdgeS002G018082E2LogY) = N3.frac (21552689870664886192081) (907643546900424925710289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082E2LogY ^ 2) = (q11EdgeS002G018082E2LogY * q11EdgeS002G018082E2LogY) := pow_two q11EdgeS002G018082E2LogY
  have hBridge8 : (q11EdgeS002G018082E2LogY ^ 2) = N3.frac (21552689870664886192081) (907643546900424925710289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082E2LogH2 = N3.frac (527132715821481538124630046777566325773903155038267081662910709192582103392) (2590891414019542294238621054890379040323155369090849811514891716357076126585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082E2LogH3 = N3.frac (83093414987248094759658390565433957300058519502415) (570905048103378816205024138890067452975534201220053) := rfl
  have hInt19 : (907643546900424925710289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (570905048103378816205024138890067452975534201220053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (518178282803908458847724210978075808064631073818169962302978343271415225317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21552689870664886192081 : Int) * (83093414987248094759658390565433957300058519502415 : Int) * (518178282803908458847724210978075808064631073818169962302978343271415225317 : Int) = (1790886603514615855381167159898103541854416244019423871986473184233375615 : Int) * 907643546900424925710289 * 570905048103378816205024138890067452975534201220053 := rfl
  have hBridge23 : ((q11EdgeS002G018082E2LogY ^ 2) * q11EdgeS002G018082E2LogH3) = N3.frac (1790886603514615855381167159898103541854416244019423871986473184233375615) (518178282803908458847724210978075808064631073818169962302978343271415225317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (518178282803908458847724210978075808064631073818169962302978343271415225317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2590891414019542294238621054890379040323155369090849811514891716357076126585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 518178282803908458847724210978075808064631073818169962302978343271415225317 + (1790886603514615855381167159898103541854416244019423871986473184233375615 : Int) * 5) * (2590891414019542294238621054890379040323155369090849811514891716357076126585 : Int) = (527132715821481538124630046777566325773903155038267081662910709192582103392 : Int) * 5 * 518178282803908458847724210978075808064631073818169962302978343271415225317 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G018082E2LogY ^ 2) * q11EdgeS002G018082E2LogH3)) = N3.frac (527132715821481538124630046777566325773903155038267081662910709192582103392) (2590891414019542294238621054890379040323155369090849811514891716357076126585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2590891414019542294238621054890379040323155369090849811514891716357076126585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2590891414019542294238621054890379040323155369090849811514891716357076126585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (527132715821481538124630046777566325773903155038267081662910709192582103392 : Int) * 2590891414019542294238621054890379040323155369090849811514891716357076126585 = (527132715821481538124630046777566325773903155038267081662910709192582103392 : Int) * 2590891414019542294238621054890379040323155369090849811514891716357076126585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G018082E2LogY ^ 2) * q11EdgeS002G018082E2LogH3)) = q11EdgeS002G018082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082E2LogY ^ 2) 2 3 q11EdgeS002G018082E2LogH3 q11EdgeS002G018082E2LogH2 q11EdgeS002G018082E2LogH3_exact hBridge32
theorem q11EdgeS002G018082E2LogH1_exact : hsum (q11EdgeS002G018082E2LogY ^ 2) 1 5 = q11EdgeS002G018082E2LogH1 := by
  have hBridge1 : q11EdgeS002G018082E2LogY = N3.frac (-146808344009) (952703283767) := rfl
  have hInt2 : (952703283767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (952703283767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (907643546900424925710289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-146808344009 : Int) * (-146808344009 : Int) * (907643546900424925710289 : Int) = (21552689870664886192081 : Int) * 952703283767 * 952703283767 := rfl
  have hBridge6 : (q11EdgeS002G018082E2LogY * q11EdgeS002G018082E2LogY) = N3.frac (21552689870664886192081) (907643546900424925710289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082E2LogY ^ 2) = (q11EdgeS002G018082E2LogY * q11EdgeS002G018082E2LogY) := pow_two q11EdgeS002G018082E2LogY
  have hBridge8 : (q11EdgeS002G018082E2LogY ^ 2) = N3.frac (21552689870664886192081) (907643546900424925710289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082E2LogH1 = N3.frac (795229752162966613883171051837553756500069824143160958596054347871858022068471401192236381647283107) (2351605872654554690231689374807629245528532066172139306225877412916093909580596737229140376000933065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082E2LogH2 = N3.frac (527132715821481538124630046777566325773903155038267081662910709192582103392) (2590891414019542294238621054890379040323155369090849811514891716357076126585) := rfl
  have hInt19 : (907643546900424925710289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2590891414019542294238621054890379040323155369090849811514891716357076126585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2351605872654554690231689374807629245528532066172139306225877412916093909580596737229140376000933065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21552689870664886192081 : Int) * (527132715821481538124630046777566325773903155038267081662910709192582103392 : Int) * (2351605872654554690231689374807629245528532066172139306225877412916093909580596737229140376000933065 : Int) = (11361127944781717139274593568344007990559135419114523187428543566493385541605822115856256313638752 : Int) * 907643546900424925710289 * 2590891414019542294238621054890379040323155369090849811514891716357076126585 := rfl
  have hBridge23 : ((q11EdgeS002G018082E2LogY ^ 2) * q11EdgeS002G018082E2LogH2) = N3.frac (11361127944781717139274593568344007990559135419114523187428543566493385541605822115856256313638752) (2351605872654554690231689374807629245528532066172139306225877412916093909580596737229140376000933065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2351605872654554690231689374807629245528532066172139306225877412916093909580596737229140376000933065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2351605872654554690231689374807629245528532066172139306225877412916093909580596737229140376000933065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2351605872654554690231689374807629245528532066172139306225877412916093909580596737229140376000933065 + (11361127944781717139274593568344007990559135419114523187428543566493385541605822115856256313638752 : Int) * 3) * (2351605872654554690231689374807629245528532066172139306225877412916093909580596737229140376000933065 : Int) = (795229752162966613883171051837553756500069824143160958596054347871858022068471401192236381647283107 : Int) * 3 * 2351605872654554690231689374807629245528532066172139306225877412916093909580596737229140376000933065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G018082E2LogY ^ 2) * q11EdgeS002G018082E2LogH2)) = N3.frac (795229752162966613883171051837553756500069824143160958596054347871858022068471401192236381647283107) (2351605872654554690231689374807629245528532066172139306225877412916093909580596737229140376000933065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2351605872654554690231689374807629245528532066172139306225877412916093909580596737229140376000933065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2351605872654554690231689374807629245528532066172139306225877412916093909580596737229140376000933065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (795229752162966613883171051837553756500069824143160958596054347871858022068471401192236381647283107 : Int) * 2351605872654554690231689374807629245528532066172139306225877412916093909580596737229140376000933065 = (795229752162966613883171051837553756500069824143160958596054347871858022068471401192236381647283107 : Int) * 2351605872654554690231689374807629245528532066172139306225877412916093909580596737229140376000933065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G018082E2LogY ^ 2) * q11EdgeS002G018082E2LogH2)) = q11EdgeS002G018082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082E2LogY ^ 2) 1 4 q11EdgeS002G018082E2LogH2 q11EdgeS002G018082E2LogH1 q11EdgeS002G018082E2LogH2_exact hBridge32
theorem q11EdgeS002G018082E2LogH0_exact : hsum (q11EdgeS002G018082E2LogY ^ 2) 0 6 = q11EdgeS002G018082E2LogH0 := by
  have hBridge1 : q11EdgeS002G018082E2LogY = N3.frac (-146808344009) (952703283767) := rfl
  have hInt2 : (952703283767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (952703283767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (907643546900424925710289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-146808344009 : Int) * (-146808344009 : Int) * (907643546900424925710289 : Int) = (21552689870664886192081 : Int) * 952703283767 * 952703283767 := rfl
  have hBridge6 : (q11EdgeS002G018082E2LogY * q11EdgeS002G018082E2LogY) = N3.frac (21552689870664886192081) (907643546900424925710289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082E2LogY ^ 2) = (q11EdgeS002G018082E2LogY * q11EdgeS002G018082E2LogY) := pow_two q11EdgeS002G018082E2LogY
  have hBridge8 : (q11EdgeS002G018082E2LogY ^ 2) = N3.frac (21552689870664886192081) (907643546900424925710289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G018082E2LogH0 = N3.frac (2151559235392343113687612021600787416531819300018814861678692168241506881554317550345808208320508102214624251501044459281452) (2134419895168048995277678847263117810569254355890758406529194336667800034824776326944512210922146093190109333511971870805785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G018082E2LogH1 = N3.frac (795229752162966613883171051837553756500069824143160958596054347871858022068471401192236381647283107) (2351605872654554690231689374807629245528532066172139306225877412916093909580596737229140376000933065) := rfl
  have hInt19 : (907643546900424925710289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2351605872654554690231689374807629245528532066172139306225877412916093909580596737229140376000933065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2134419895168048995277678847263117810569254355890758406529194336667800034824776326944512210922146093190109333511971870805785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21552689870664886192081 : Int) * (795229752162966613883171051837553756500069824143160958596054347871858022068471401192236381647283107 : Int) * (2134419895168048995277678847263117810569254355890758406529194336667800034824776326944512210922146093190109333511971870805785 : Int) = (17139340224294118409933174337669605962564944128056455149497831573706846729541223401295997398362009024514917989072588475667 : Int) * 907643546900424925710289 * 2351605872654554690231689374807629245528532066172139306225877412916093909580596737229140376000933065 := rfl
  have hBridge23 : ((q11EdgeS002G018082E2LogY ^ 2) * q11EdgeS002G018082E2LogH1) = N3.frac (17139340224294118409933174337669605962564944128056455149497831573706846729541223401295997398362009024514917989072588475667) (2134419895168048995277678847263117810569254355890758406529194336667800034824776326944512210922146093190109333511971870805785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2134419895168048995277678847263117810569254355890758406529194336667800034824776326944512210922146093190109333511971870805785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2134419895168048995277678847263117810569254355890758406529194336667800034824776326944512210922146093190109333511971870805785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2134419895168048995277678847263117810569254355890758406529194336667800034824776326944512210922146093190109333511971870805785 + (17139340224294118409933174337669605962564944128056455149497831573706846729541223401295997398362009024514917989072588475667 : Int) * 1) * (2134419895168048995277678847263117810569254355890758406529194336667800034824776326944512210922146093190109333511971870805785 : Int) = (2151559235392343113687612021600787416531819300018814861678692168241506881554317550345808208320508102214624251501044459281452 : Int) * 1 * 2134419895168048995277678847263117810569254355890758406529194336667800034824776326944512210922146093190109333511971870805785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G018082E2LogY ^ 2) * q11EdgeS002G018082E2LogH1)) = N3.frac (2151559235392343113687612021600787416531819300018814861678692168241506881554317550345808208320508102214624251501044459281452) (2134419895168048995277678847263117810569254355890758406529194336667800034824776326944512210922146093190109333511971870805785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2134419895168048995277678847263117810569254355890758406529194336667800034824776326944512210922146093190109333511971870805785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2134419895168048995277678847263117810569254355890758406529194336667800034824776326944512210922146093190109333511971870805785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2151559235392343113687612021600787416531819300018814861678692168241506881554317550345808208320508102214624251501044459281452 : Int) * 2134419895168048995277678847263117810569254355890758406529194336667800034824776326944512210922146093190109333511971870805785 = (2151559235392343113687612021600787416531819300018814861678692168241506881554317550345808208320508102214624251501044459281452 : Int) * 2134419895168048995277678847263117810569254355890758406529194336667800034824776326944512210922146093190109333511971870805785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G018082E2LogY ^ 2) * q11EdgeS002G018082E2LogH1)) = q11EdgeS002G018082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G018082E2LogY ^ 2) 0 5 q11EdgeS002G018082E2LogH1 q11EdgeS002G018082E2LogH0 q11EdgeS002G018082E2LogH1_exact hBridge32
theorem q11EdgeS002G018082E2LogP0_exact : (q11EdgeS002G018082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G018082E2LogP0 := by
  have hBridge1 : q11EdgeS002G018082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G018082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G018082E2LogP1_exact : (q11EdgeS002G018082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G018082E2LogP1 := by
  have hBridge1 : q11EdgeS002G018082E2LogP1 = N3.frac (21552689870664886192081) (907643546900424925710289) := rfl
  have hBridge2 : q11EdgeS002G018082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G018082E2LogY = N3.frac (-146808344009) (952703283767) := rfl
  have hInt4 : (952703283767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (952703283767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (907643546900424925710289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-146808344009 : Int) * (-146808344009 : Int) * (907643546900424925710289 : Int) = (21552689870664886192081 : Int) * 952703283767 * 952703283767 := rfl
  have hBridge8 : (q11EdgeS002G018082E2LogY * q11EdgeS002G018082E2LogY) = N3.frac (21552689870664886192081) (907643546900424925710289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082E2LogY ^ 2) = (q11EdgeS002G018082E2LogY * q11EdgeS002G018082E2LogY) := pow_two q11EdgeS002G018082E2LogY
  have hBridge10 : (q11EdgeS002G018082E2LogY ^ 2) = N3.frac (21552689870664886192081) (907643546900424925710289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (907643546900424925710289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (907643546900424925710289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (21552689870664886192081 : Int) * (907643546900424925710289 : Int) = (21552689870664886192081 : Int) * 1 * 907643546900424925710289 := rfl
  have hBridge15 : (q11EdgeS002G018082E2LogP0 * (q11EdgeS002G018082E2LogY ^ 2)) = N3.frac (21552689870664886192081) (907643546900424925710289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (907643546900424925710289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (907643546900424925710289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21552689870664886192081 : Int) * 907643546900424925710289 = (21552689870664886192081 : Int) * 907643546900424925710289 := rfl
  have hBridge19 : (q11EdgeS002G018082E2LogP0 * (q11EdgeS002G018082E2LogY ^ 2)) = q11EdgeS002G018082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082E2LogY ^ 2) 0 q11EdgeS002G018082E2LogP0 q11EdgeS002G018082E2LogP1 q11EdgeS002G018082E2LogP0_exact hBridge19
theorem q11EdgeS002G018082E2LogP2_exact : (q11EdgeS002G018082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G018082E2LogP2 := by
  have hBridge1 : q11EdgeS002G018082E2LogP2 = N3.frac (464518440661060788693976159487359972427110561) (823816808229983861767711600129967464611160463521) := rfl
  have hBridge2 : q11EdgeS002G018082E2LogP1 = N3.frac (21552689870664886192081) (907643546900424925710289) := rfl
  have hBridge3 : q11EdgeS002G018082E2LogY = N3.frac (-146808344009) (952703283767) := rfl
  have hInt4 : (952703283767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (952703283767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (907643546900424925710289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-146808344009 : Int) * (-146808344009 : Int) * (907643546900424925710289 : Int) = (21552689870664886192081 : Int) * 952703283767 * 952703283767 := rfl
  have hBridge8 : (q11EdgeS002G018082E2LogY * q11EdgeS002G018082E2LogY) = N3.frac (21552689870664886192081) (907643546900424925710289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082E2LogY ^ 2) = (q11EdgeS002G018082E2LogY * q11EdgeS002G018082E2LogY) := pow_two q11EdgeS002G018082E2LogY
  have hBridge10 : (q11EdgeS002G018082E2LogY ^ 2) = N3.frac (21552689870664886192081) (907643546900424925710289) := hBridge9.trans hBridge8
  have hInt11 : (907643546900424925710289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (907643546900424925710289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (823816808229983861767711600129967464611160463521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21552689870664886192081 : Int) * (21552689870664886192081 : Int) * (823816808229983861767711600129967464611160463521 : Int) = (464518440661060788693976159487359972427110561 : Int) * 907643546900424925710289 * 907643546900424925710289 := rfl
  have hBridge15 : (q11EdgeS002G018082E2LogP1 * (q11EdgeS002G018082E2LogY ^ 2)) = N3.frac (464518440661060788693976159487359972427110561) (823816808229983861767711600129967464611160463521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (823816808229983861767711600129967464611160463521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (823816808229983861767711600129967464611160463521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (464518440661060788693976159487359972427110561 : Int) * 823816808229983861767711600129967464611160463521 = (464518440661060788693976159487359972427110561 : Int) * 823816808229983861767711600129967464611160463521 := rfl
  have hBridge19 : (q11EdgeS002G018082E2LogP1 * (q11EdgeS002G018082E2LogY ^ 2)) = q11EdgeS002G018082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082E2LogY ^ 2) 1 q11EdgeS002G018082E2LogP1 q11EdgeS002G018082E2LogP2 q11EdgeS002G018082E2LogP1_exact hBridge19
theorem q11EdgeS002G018082E2LogP3_exact : (q11EdgeS002G018082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G018082E2LogP3 := by
  have hBridge1 : q11EdgeS002G018082E2LogP3 = N3.frac (10011621890772692861101407166773528056677812614553479766232869667441) (747732009818049724166990203431566822604085243604862860466058215398867569) := rfl
  have hBridge2 : q11EdgeS002G018082E2LogP2 = N3.frac (464518440661060788693976159487359972427110561) (823816808229983861767711600129967464611160463521) := rfl
  have hBridge3 : q11EdgeS002G018082E2LogY = N3.frac (-146808344009) (952703283767) := rfl
  have hInt4 : (952703283767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (952703283767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (907643546900424925710289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-146808344009 : Int) * (-146808344009 : Int) * (907643546900424925710289 : Int) = (21552689870664886192081 : Int) * 952703283767 * 952703283767 := rfl
  have hBridge8 : (q11EdgeS002G018082E2LogY * q11EdgeS002G018082E2LogY) = N3.frac (21552689870664886192081) (907643546900424925710289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082E2LogY ^ 2) = (q11EdgeS002G018082E2LogY * q11EdgeS002G018082E2LogY) := pow_two q11EdgeS002G018082E2LogY
  have hBridge10 : (q11EdgeS002G018082E2LogY ^ 2) = N3.frac (21552689870664886192081) (907643546900424925710289) := hBridge9.trans hBridge8
  have hInt11 : (823816808229983861767711600129967464611160463521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (907643546900424925710289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (747732009818049724166990203431566822604085243604862860466058215398867569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (464518440661060788693976159487359972427110561 : Int) * (21552689870664886192081 : Int) * (747732009818049724166990203431566822604085243604862860466058215398867569 : Int) = (10011621890772692861101407166773528056677812614553479766232869667441 : Int) * 823816808229983861767711600129967464611160463521 * 907643546900424925710289 := rfl
  have hBridge15 : (q11EdgeS002G018082E2LogP2 * (q11EdgeS002G018082E2LogY ^ 2)) = N3.frac (10011621890772692861101407166773528056677812614553479766232869667441) (747732009818049724166990203431566822604085243604862860466058215398867569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (747732009818049724166990203431566822604085243604862860466058215398867569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (747732009818049724166990203431566822604085243604862860466058215398867569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10011621890772692861101407166773528056677812614553479766232869667441 : Int) * 747732009818049724166990203431566822604085243604862860466058215398867569 = (10011621890772692861101407166773528056677812614553479766232869667441 : Int) * 747732009818049724166990203431566822604085243604862860466058215398867569 := rfl
  have hBridge19 : (q11EdgeS002G018082E2LogP2 * (q11EdgeS002G018082E2LogY ^ 2)) = q11EdgeS002G018082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082E2LogY ^ 2) 2 q11EdgeS002G018082E2LogP2 q11EdgeS002G018082E2LogP3 q11EdgeS002G018082E2LogP2_exact hBridge19
theorem q11EdgeS002G018082E2LogP4_exact : (q11EdgeS002G018082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G018082E2LogP4 := by
  have hBridge1 : q11EdgeS002G018082E2LogP4 = N3.frac (215777381714183453055592252353221106390027451767963324703708067906384364282152015317734721) (678674133522238005838871392440874241133775488072767476544264765632350334655294873659203571717441) := rfl
  have hBridge2 : q11EdgeS002G018082E2LogP3 = N3.frac (10011621890772692861101407166773528056677812614553479766232869667441) (747732009818049724166990203431566822604085243604862860466058215398867569) := rfl
  have hBridge3 : q11EdgeS002G018082E2LogY = N3.frac (-146808344009) (952703283767) := rfl
  have hInt4 : (952703283767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (952703283767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (907643546900424925710289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-146808344009 : Int) * (-146808344009 : Int) * (907643546900424925710289 : Int) = (21552689870664886192081 : Int) * 952703283767 * 952703283767 := rfl
  have hBridge8 : (q11EdgeS002G018082E2LogY * q11EdgeS002G018082E2LogY) = N3.frac (21552689870664886192081) (907643546900424925710289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082E2LogY ^ 2) = (q11EdgeS002G018082E2LogY * q11EdgeS002G018082E2LogY) := pow_two q11EdgeS002G018082E2LogY
  have hBridge10 : (q11EdgeS002G018082E2LogY ^ 2) = N3.frac (21552689870664886192081) (907643546900424925710289) := hBridge9.trans hBridge8
  have hInt11 : (747732009818049724166990203431566822604085243604862860466058215398867569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (907643546900424925710289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (678674133522238005838871392440874241133775488072767476544264765632350334655294873659203571717441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10011621890772692861101407166773528056677812614553479766232869667441 : Int) * (21552689870664886192081 : Int) * (678674133522238005838871392440874241133775488072767476544264765632350334655294873659203571717441 : Int) = (215777381714183453055592252353221106390027451767963324703708067906384364282152015317734721 : Int) * 747732009818049724166990203431566822604085243604862860466058215398867569 * 907643546900424925710289 := rfl
  have hBridge15 : (q11EdgeS002G018082E2LogP3 * (q11EdgeS002G018082E2LogY ^ 2)) = N3.frac (215777381714183453055592252353221106390027451767963324703708067906384364282152015317734721) (678674133522238005838871392440874241133775488072767476544264765632350334655294873659203571717441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (678674133522238005838871392440874241133775488072767476544264765632350334655294873659203571717441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (678674133522238005838871392440874241133775488072767476544264765632350334655294873659203571717441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (215777381714183453055592252353221106390027451767963324703708067906384364282152015317734721 : Int) * 678674133522238005838871392440874241133775488072767476544264765632350334655294873659203571717441 = (215777381714183453055592252353221106390027451767963324703708067906384364282152015317734721 : Int) * 678674133522238005838871392440874241133775488072767476544264765632350334655294873659203571717441 := rfl
  have hBridge19 : (q11EdgeS002G018082E2LogP3 * (q11EdgeS002G018082E2LogY ^ 2)) = q11EdgeS002G018082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082E2LogY ^ 2) 3 q11EdgeS002G018082E2LogP3 q11EdgeS002G018082E2LogP4 q11EdgeS002G018082E2LogP3_exact hBridge19
theorem q11EdgeS002G018082E2LogP5_exact : (q11EdgeS002G018082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G018082E2LogP5 := by
  have hBridge1 : q11EdgeS002G018082E2LogP5 = N3.frac (4650582989189872345658035520554144558231876121543599867672186652754315411241281228294943953180564891952608944401) (615994197739696679733817849137984938115224922334995211119536605098932188982619430575616799688931051425716979368534450449) := rfl
  have hBridge2 : q11EdgeS002G018082E2LogP4 = N3.frac (215777381714183453055592252353221106390027451767963324703708067906384364282152015317734721) (678674133522238005838871392440874241133775488072767476544264765632350334655294873659203571717441) := rfl
  have hBridge3 : q11EdgeS002G018082E2LogY = N3.frac (-146808344009) (952703283767) := rfl
  have hInt4 : (952703283767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (952703283767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (907643546900424925710289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-146808344009 : Int) * (-146808344009 : Int) * (907643546900424925710289 : Int) = (21552689870664886192081 : Int) * 952703283767 * 952703283767 := rfl
  have hBridge8 : (q11EdgeS002G018082E2LogY * q11EdgeS002G018082E2LogY) = N3.frac (21552689870664886192081) (907643546900424925710289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082E2LogY ^ 2) = (q11EdgeS002G018082E2LogY * q11EdgeS002G018082E2LogY) := pow_two q11EdgeS002G018082E2LogY
  have hBridge10 : (q11EdgeS002G018082E2LogY ^ 2) = N3.frac (21552689870664886192081) (907643546900424925710289) := hBridge9.trans hBridge8
  have hInt11 : (678674133522238005838871392440874241133775488072767476544264765632350334655294873659203571717441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (907643546900424925710289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (615994197739696679733817849137984938115224922334995211119536605098932188982619430575616799688931051425716979368534450449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (215777381714183453055592252353221106390027451767963324703708067906384364282152015317734721 : Int) * (21552689870664886192081 : Int) * (615994197739696679733817849137984938115224922334995211119536605098932188982619430575616799688931051425716979368534450449 : Int) = (4650582989189872345658035520554144558231876121543599867672186652754315411241281228294943953180564891952608944401 : Int) * 678674133522238005838871392440874241133775488072767476544264765632350334655294873659203571717441 * 907643546900424925710289 := rfl
  have hBridge15 : (q11EdgeS002G018082E2LogP4 * (q11EdgeS002G018082E2LogY ^ 2)) = N3.frac (4650582989189872345658035520554144558231876121543599867672186652754315411241281228294943953180564891952608944401) (615994197739696679733817849137984938115224922334995211119536605098932188982619430575616799688931051425716979368534450449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (615994197739696679733817849137984938115224922334995211119536605098932188982619430575616799688931051425716979368534450449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (615994197739696679733817849137984938115224922334995211119536605098932188982619430575616799688931051425716979368534450449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4650582989189872345658035520554144558231876121543599867672186652754315411241281228294943953180564891952608944401 : Int) * 615994197739696679733817849137984938115224922334995211119536605098932188982619430575616799688931051425716979368534450449 = (4650582989189872345658035520554144558231876121543599867672186652754315411241281228294943953180564891952608944401 : Int) * 615994197739696679733817849137984938115224922334995211119536605098932188982619430575616799688931051425716979368534450449 := rfl
  have hBridge19 : (q11EdgeS002G018082E2LogP4 * (q11EdgeS002G018082E2LogY ^ 2)) = q11EdgeS002G018082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082E2LogY ^ 2) 4 q11EdgeS002G018082E2LogP4 q11EdgeS002G018082E2LogP5 q11EdgeS002G018082E2LogP4_exact hBridge19
theorem q11EdgeS002G018082E2LogP6_exact : (q11EdgeS002G018082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G018082E2LogP6 := by
  have hBridge1 : q11EdgeS002G018082E2LogP6 = N3.frac (100232572883798989625496209258942546838180065378192833707997312995400437039789336259113824929325166945040181855689713279626081935488481) (559103158506540009095764223800097064250678453895610879074098716836865820013572001880030025866701312878316161090888951233951919618154007599969761) := rfl
  have hBridge2 : q11EdgeS002G018082E2LogP5 = N3.frac (4650582989189872345658035520554144558231876121543599867672186652754315411241281228294943953180564891952608944401) (615994197739696679733817849137984938115224922334995211119536605098932188982619430575616799688931051425716979368534450449) := rfl
  have hBridge3 : q11EdgeS002G018082E2LogY = N3.frac (-146808344009) (952703283767) := rfl
  have hInt4 : (952703283767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (952703283767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (907643546900424925710289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-146808344009 : Int) * (-146808344009 : Int) * (907643546900424925710289 : Int) = (21552689870664886192081 : Int) * 952703283767 * 952703283767 := rfl
  have hBridge8 : (q11EdgeS002G018082E2LogY * q11EdgeS002G018082E2LogY) = N3.frac (21552689870664886192081) (907643546900424925710289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082E2LogY ^ 2) = (q11EdgeS002G018082E2LogY * q11EdgeS002G018082E2LogY) := pow_two q11EdgeS002G018082E2LogY
  have hBridge10 : (q11EdgeS002G018082E2LogY ^ 2) = N3.frac (21552689870664886192081) (907643546900424925710289) := hBridge9.trans hBridge8
  have hInt11 : (615994197739696679733817849137984938115224922334995211119536605098932188982619430575616799688931051425716979368534450449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (907643546900424925710289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (559103158506540009095764223800097064250678453895610879074098716836865820013572001880030025866701312878316161090888951233951919618154007599969761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4650582989189872345658035520554144558231876121543599867672186652754315411241281228294943953180564891952608944401 : Int) * (21552689870664886192081 : Int) * (559103158506540009095764223800097064250678453895610879074098716836865820013572001880030025866701312878316161090888951233951919618154007599969761 : Int) = (100232572883798989625496209258942546838180065378192833707997312995400437039789336259113824929325166945040181855689713279626081935488481 : Int) * 615994197739696679733817849137984938115224922334995211119536605098932188982619430575616799688931051425716979368534450449 * 907643546900424925710289 := rfl
  have hBridge15 : (q11EdgeS002G018082E2LogP5 * (q11EdgeS002G018082E2LogY ^ 2)) = N3.frac (100232572883798989625496209258942546838180065378192833707997312995400437039789336259113824929325166945040181855689713279626081935488481) (559103158506540009095764223800097064250678453895610879074098716836865820013572001880030025866701312878316161090888951233951919618154007599969761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (559103158506540009095764223800097064250678453895610879074098716836865820013572001880030025866701312878316161090888951233951919618154007599969761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (559103158506540009095764223800097064250678453895610879074098716836865820013572001880030025866701312878316161090888951233951919618154007599969761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (100232572883798989625496209258942546838180065378192833707997312995400437039789336259113824929325166945040181855689713279626081935488481 : Int) * 559103158506540009095764223800097064250678453895610879074098716836865820013572001880030025866701312878316161090888951233951919618154007599969761 = (100232572883798989625496209258942546838180065378192833707997312995400437039789336259113824929325166945040181855689713279626081935488481 : Int) * 559103158506540009095764223800097064250678453895610879074098716836865820013572001880030025866701312878316161090888951233951919618154007599969761 := rfl
  have hBridge19 : (q11EdgeS002G018082E2LogP5 * (q11EdgeS002G018082E2LogY ^ 2)) = q11EdgeS002G018082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082E2LogY ^ 2) 5 q11EdgeS002G018082E2LogP5 q11EdgeS002G018082E2LogP6 q11EdgeS002G018082E2LogP5_exact hBridge19
def q11EdgeS002G018082E2LogPositive : QI := ⟨((-1865829847057 : Rat) / 1099511627776), ((-932914923465 : Rat) / 549755813888)⟩
theorem q11EdgeS002G018082E2LogPositive_exact : logPos q11EdgeS002G018082E2LogArgument q11EdgeS002G018082E2LogK = q11EdgeS002G018082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G018082E2LogArgument q11EdgeS002G018082E2LogK q11EdgeS002G018082E2LogDown q11EdgeS002G018082E2LogUp q11EdgeS002G018082E2LogY q11EdgeS002G018082E2LogH0 q11EdgeS002G018082E2LogP6 q11EdgeS002G018082E2LogPositive
    q11EdgeS002G018082E2LogDown_exact q11EdgeS002G018082E2LogUp_exact q11EdgeS002G018082E2LogY_exact q11EdgeS002G018082E2LogH0_exact q11EdgeS002G018082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082E2LogDown = N3.frac (402947469879) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G018082E2LogUp = N3.frac (805894939759) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G018082E2LogY = N3.frac (-146808344009) (952703283767) := rfl
  have hBridge7 : q11EdgeS002G018082E2LogH0 = N3.frac (2151559235392343113687612021600787416531819300018814861678692168241506881554317550345808208320508102214624251501044459281452) (2134419895168048995277678847263117810569254355890758406529194336667800034824776326944512210922146093190109333511971870805785) := rfl
  have hBridge8 : q11EdgeS002G018082E2LogP6 = N3.frac (100232572883798989625496209258942546838180065378192833707997312995400437039789336259113824929325166945040181855689713279626081935488481) (559103158506540009095764223800097064250678453895610879074098716836865820013572001880030025866701312878316161090888951233951919618154007599969761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (402947469879 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 402947469878 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G018082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (952703283767 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 952703283766 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-146808344009 : Int) * 1 < (0 : Int) * 952703283767 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146808344008 rfl
  have hBridge16 : q11EdgeS002G018082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G018082E2LogY) = N3.frac (146808344009) (952703283767) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-146808344009) (952703283767))
  have hInt18 : (952703283767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2134419895168048995277678847263117810569254355890758406529194336667800034824776326944512210922146093190109333511971870805785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2033468843064216174099789713785207578795912084425794014228423777696312429789281363131321584945557906165127158642611379924005649800192095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-146808344009 : Int) * (2151559235392343113687612021600787416531819300018814861678692168241506881554317550345808208320508102214624251501044459281452 : Int) * (2033468843064216174099789713785207578795912084425794014228423777696312429789281363131321584945557906165127158642611379924005649800192095 : Int) = (-315866848385220115918813142228892337911481701491787752385807191060413246859767067550393588358253089599596291865039469600994798169021068 : Int) * 952703283767 * 2134419895168048995277678847263117810569254355890758406529194336667800034824776326944512210922146093190109333511971870805785 := rfl
  have hBridge22 : (q11EdgeS002G018082E2LogY * q11EdgeS002G018082E2LogH0) = N3.frac (-315866848385220115918813142228892337911481701491787752385807191060413246859767067550393588358253089599596291865039469600994798169021068) (2033468843064216174099789713785207578795912084425794014228423777696312429789281363131321584945557906165127158642611379924005649800192095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2033468843064216174099789713785207578795912084425794014228423777696312429789281363131321584945557906165127158642611379924005649800192095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2033468843064216174099789713785207578795912084425794014228423777696312429789281363131321584945557906165127158642611379924005649800192095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-315866848385220115918813142228892337911481701491787752385807191060413246859767067550393588358253089599596291865039469600994798169021068 : Int) * (2033468843064216174099789713785207578795912084425794014228423777696312429789281363131321584945557906165127158642611379924005649800192095 : Int) = (-631733696770440231837626284457784675822963402983575504771614382120826493719534135100787176716506179199192583730078939201989596338042136 : Int) * 1 * 2033468843064216174099789713785207578795912084425794014228423777696312429789281363131321584945557906165127158642611379924005649800192095 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G018082E2LogY * q11EdgeS002G018082E2LogH0)) = N3.frac (-631733696770440231837626284457784675822963402983575504771614382120826493719534135100787176716506179199192583730078939201989596338042136) (2033468843064216174099789713785207578795912084425794014228423777696312429789281363131321584945557906165127158642611379924005649800192095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (952703283767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (559103158506540009095764223800097064250678453895610879074098716836865820013572001880030025866701312878316161090888951233951919618154007599969761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (532659415073682166210900624384750368484957746283982997922343392046403157971293234698396503223764290999341893160915260785724720480808551787222265834602169687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (146808344009 : Int) * (100232572883798989625496209258942546838180065378192833707997312995400437039789336259113824929325166945040181855689713279626081935488481 : Int) * (532659415073682166210900624384750368484957746283982997922343392046403157971293234698396503223764290999341893160915260785724720480808551787222265834602169687 : Int) = (14714978040831927251746469566212288375786134293527844217742200580676393595646338498417759571712169221088814614198015421117921447674013464104860329 : Int) * 952703283767 * 559103158506540009095764223800097064250678453895610879074098716836865820013572001880030025866701312878316161090888951233951919618154007599969761 := rfl
  have hBridge32 : ((-q11EdgeS002G018082E2LogY) * q11EdgeS002G018082E2LogP6) = N3.frac (14714978040831927251746469566212288375786134293527844217742200580676393595646338498417759571712169221088814614198015421117921447674013464104860329) (532659415073682166210900624384750368484957746283982997922343392046403157971293234698396503223764290999341893160915260785724720480808551787222265834602169687) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (952703283767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (952703283767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (907643546900424925710289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-146808344009 : Int) * (-146808344009 : Int) * (907643546900424925710289 : Int) = (21552689870664886192081 : Int) * 952703283767 * 952703283767 := rfl
  have hBridge37 : (q11EdgeS002G018082E2LogY * q11EdgeS002G018082E2LogY) = N3.frac (21552689870664886192081) (907643546900424925710289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G018082E2LogY ^ 2) = (q11EdgeS002G018082E2LogY * q11EdgeS002G018082E2LogY) := pow_two q11EdgeS002G018082E2LogY
  have hBridge39 : (q11EdgeS002G018082E2LogY ^ 2) = N3.frac (21552689870664886192081) (907643546900424925710289) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (907643546900424925710289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (907643546900424925710289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 907643546900424925710289 - (21552689870664886192081 : Int) * 1) * (907643546900424925710289 : Int) = (886090857029760039518208 : Int) * 1 * 907643546900424925710289 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G018082E2LogY ^ 2)) = N3.frac (886090857029760039518208) (907643546900424925710289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (532659415073682166210900624384750368484957746283982997922343392046403157971293234698396503223764290999341893160915260785724720480808551787222265834602169687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (907643546900424925710289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (520011010070443269515145641004323568352125601776269822983806392742750152297197480383932292499859426416179110987390092488887814562351132861503201652626161664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (886090857029760039518208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (14714978040831927251746469566212288375786134293527844217742200580676393595646338498417759571712169221088814614198015421117921447674013464104860329 : Int) * 907643546900424925710289 * (520011010070443269515145641004323568352125601776269822983806392742750152297197480383932292499859426416179110987390092488887814562351132861503201652626161664 : Int) = (14714978040831927251746469566212288375786134293527844217742200580676393595646338498417759571712169221088814614198015421117921447674013464104860329 : Int) * 532659415073682166210900624384750368484957746283982997922343392046403157971293234698396503223764290999341893160915260785724720480808551787222265834602169687 * (886090857029760039518208 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G018082E2LogY) * q11EdgeS002G018082E2LogP6) / ((1 : Rat) - (q11EdgeS002G018082E2LogY ^ 2))) = N3.frac (14714978040831927251746469566212288375786134293527844217742200580676393595646338498417759571712169221088814614198015421117921447674013464104860329) (520011010070443269515145641004323568352125601776269822983806392742750152297197480383932292499859426416179110987390092488887814562351132861503201652626161664) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (520011010070443269515145641004323568352125601776269822983806392742750152297197480383932292499859426416179110987390092488887814562351132861503201652626161664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (260005505035221634757572820502161784176062800888134911491903196371375076148598740191966146249929713208089555493695046244443907281175566430751600826313080832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (14714978040831927251746469566212288375786134293527844217742200580676393595646338498417759571712169221088814614198015421117921447674013464104860329 : Int) * (260005505035221634757572820502161784176062800888134911491903196371375076148598740191966146249929713208089555493695046244443907281175566430751600826313080832 : Int) = (14714978040831927251746469566212288375786134293527844217742200580676393595646338498417759571712169221088814614198015421117921447674013464104860329 : Int) * 1 * 520011010070443269515145641004323568352125601776269822983806392742750152297197480383932292499859426416179110987390092488887814562351132861503201652626161664 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G018082E2LogY) * q11EdgeS002G018082E2LogP6) / ((1 : Rat) - (q11EdgeS002G018082E2LogY ^ 2)))) = N3.frac (14714978040831927251746469566212288375786134293527844217742200580676393595646338498417759571712169221088814614198015421117921447674013464104860329) (260005505035221634757572820502161784176062800888134911491903196371375076148598740191966146249929713208089555493695046244443907281175566430751600826313080832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS002G018082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS002G018082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS002G018082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS002G018082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((805894939759 : Int) * 549755813888 - (402947469879 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G018082E2LogUp - q11EdgeS002G018082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (805894939758 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (402947469879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (805894939758 : Int) = (1 : Int) * 1099511627776 * (402947469879 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G018082E2LogUp - q11EdgeS002G018082E2LogDown) / q11EdgeS002G018082E2LogDown) = N3.frac (1) (805894939758) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2033468843064216174099789713785207578795912084425794014228423777696312429789281363131321584945557906165127158642611379924005649800192095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (260005505035221634757572820502161784176062800888134911491903196371375076148598740191966146249929713208089555493695046244443907281175566430751600826313080832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (300306358315680988144996607679996860723352535025795822773148191808938212951631544921720898918668818755343436595217778412332712909757779227518098954391608360960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-631733696770440231837626284457784675822963402983575504771614382120826493719534135100787176716506179199192583730078939201989596338042136 : Int) * 260005505035221634757572820502161784176062800888134911491903196371375076148598740191966146249929713208089555493695046244443907281175566430751600826313080832 - (14714978040831927251746469566212288375786134293527844217742200580676393595646338498417759571712169221088814614198015421117921447674013464104860329 : Int) * 2033468843064216174099789713785207578795912084425794014228423777696312429789281363131321584945557906165127158642611379924005649800192095) * (300306358315680988144996607679996860723352535025795822773148191808938212951631544921720898918668818755343436595217778412332712909757779227518098954391608360960 : Int) = (-93295575481312122483353024329700054894714897982657352643110913345113783445649995320905877194202920099410883339365263893717868254322266635555080199399020882043 : Int) * 2033468843064216174099789713785207578795912084425794014228423777696312429789281363131321584945557906165127158642611379924005649800192095 * 260005505035221634757572820502161784176062800888134911491903196371375076148598740191966146249929713208089555493695046244443907281175566430751600826313080832 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G018082E2LogY * q11EdgeS002G018082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G018082E2LogY) * q11EdgeS002G018082E2LogP6) / ((1 : Rat) - (q11EdgeS002G018082E2LogY ^ 2))))) = N3.frac (-93295575481312122483353024329700054894714897982657352643110913345113783445649995320905877194202920099410883339365263893717868254322266635555080199399020882043) (300306358315680988144996607679996860723352535025795822773148191808938212951631544921720898918668818755343436595217778412332712909757779227518098954391608360960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G018082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (300306358315680988144996607679996860723352535025795822773148191808938212951631544921720898918668818755343436595217778412332712909757779227518098954391608360960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (28639446097915743650912915008544622490248921873645384099306887799161740584529070369884576694361574054273933085939195481522818842864778445007142920912896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-93295575481312122483353024329700054894714897982657352643110913345113783445649995320905877194202920099410883339365263893717868254322266635555080199399020882043 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 300306358315680988144996607679996860723352535025795822773148191808938212951631544921720898918668818755343436595217778412332712909757779227518098954391608360960) * (28639446097915743650912915008544622490248921873645384099306887799161740584529070369884576694361574054273933085939195481522818842864778445007142920912896000000000000000000000 : Int) = (-48600062048224453865291807196814786758906977862799942904635778454098485547811698953863601859810672084418099977835841900710471087359911764109033887840682474383792401584705931 : Int) * 300306358315680988144996607679996860723352535025795822773148191808938212951631544921720898918668818755343436595217778412332712909757779227518098954391608360960 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G018082E2LogY * q11EdgeS002G018082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G018082E2LogY) * q11EdgeS002G018082E2LogP6) / ((1 : Rat) - (q11EdgeS002G018082E2LogY ^ 2))))) + ((q11EdgeS002G018082E2LogK : Rat) * L2.hi)) = N3.frac (-48600062048224453865291807196814786758906977862799942904635778454098485547811698953863601859810672084418099977835841900710471087359911764109033887840682474383792401584705931) (28639446097915743650912915008544622490248921873645384099306887799161740584529070369884576694361574054273933085939195481522818842864778445007142920912896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2033468843064216174099789713785207578795912084425794014228423777696312429789281363131321584945557906165127158642611379924005649800192095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (260005505035221634757572820502161784176062800888134911491903196371375076148598740191966146249929713208089555493695046244443907281175566430751600826313080832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (300306358315680988144996607679996860723352535025795822773148191808938212951631544921720898918668818755343436595217778412332712909757779227518098954391608360960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-631733696770440231837626284457784675822963402983575504771614382120826493719534135100787176716506179199192583730078939201989596338042136 : Int) * 260005505035221634757572820502161784176062800888134911491903196371375076148598740191966146249929713208089555493695046244443907281175566430751600826313080832 + (14714978040831927251746469566212288375786134293527844217742200580676393595646338498417759571712169221088814614198015421117921447674013464104860329 : Int) * 2033468843064216174099789713785207578795912084425794014228423777696312429789281363131321584945557906165127158642611379924005649800192095) * (300306358315680988144996607679996860723352535025795822773148191808938212951631544921720898918668818755343436595217778412332712909757779227518098954391608360960 : Int) = (-93295575447320523209031272378165710196764511834591382425061593202129300104287526114962835262857895488755772438650102134920452631539868091428109097316793522053 : Int) * 2033468843064216174099789713785207578795912084425794014228423777696312429789281363131321584945557906165127158642611379924005649800192095 * 260005505035221634757572820502161784176062800888134911491903196371375076148598740191966146249929713208089555493695046244443907281175566430751600826313080832 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G018082E2LogY * q11EdgeS002G018082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G018082E2LogY) * q11EdgeS002G018082E2LogP6) / ((1 : Rat) - (q11EdgeS002G018082E2LogY ^ 2))))) = N3.frac (-93295575447320523209031272378165710196764511834591382425061593202129300104287526114962835262857895488755772438650102134920452631539868091428109097316793522053) (300306358315680988144996607679996860723352535025795822773148191808938212951631544921720898918668818755343436595217778412332712909757779227518098954391608360960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (300306358315680988144996607679996860723352535025795822773148191808938212951631544921720898918668818755343436595217778412332712909757779227518098954391608360960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (805894939758 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (300306358315680988144996607679996860723352535025795822773148191808938212951631544921720898918668818755343436595217778412332712909757779227518098954391608360960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-93295575447320523209031272378165710196764511834591382425061593202129300104287526114962835262857895488755772438650102134920452631539868091428109097316793522053 : Int) * 805894939758 + (1 : Int) * 300306358315680988144996607679996860723352535025795822773148191808938212951631544921720898918668818755343436595217778412332712909757779227518098954391608360960) * (300306358315680988144996607679996860723352535025795822773148191808938212951631544921720898918668818755343436595217778412332712909757779227518098954391608360960 : Int) = (-93295575446947886102753053075952042396820632712692724912054660882985038182203923507784456185482265564036836667025421263579592060710597254896437460728303916933 : Int) * 300306358315680988144996607679996860723352535025795822773148191808938212951631544921720898918668818755343436595217778412332712909757779227518098954391608360960 * 805894939758 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G018082E2LogY * q11EdgeS002G018082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G018082E2LogY) * q11EdgeS002G018082E2LogP6) / ((1 : Rat) - (q11EdgeS002G018082E2LogY ^ 2))))) + ((q11EdgeS002G018082E2LogUp - q11EdgeS002G018082E2LogDown) / q11EdgeS002G018082E2LogDown)) = N3.frac (-93295575446947886102753053075952042396820632712692724912054660882985038182203923507784456185482265564036836667025421263579592060710597254896437460728303916933) (300306358315680988144996607679996860723352535025795822773148191808938212951631544921720898918668818755343436595217778412332712909757779227518098954391608360960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G018082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (300306358315680988144996607679996860723352535025795822773148191808938212951631544921720898918668818755343436595217778412332712909757779227518098954391608360960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (28639446097915743650912915008544622490248921873645384099306887799161740584529070369884576694361574054273933085939195481522818842864778445007142920912896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-93295575446947886102753053075952042396820632712692724912054660882985038182203923507784456185482265564036836667025421263579592060710597254896437460728303916933 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 300306358315680988144996607679996860723352535025795822773148191808938212951631544921720898918668818755343436595217778412332712909757779227518098954391608360960) * (28639446097915743650912915008544622490248921873645384099306887799161740584529070369884576694361574054273933085939195481522818842864778445007142920912896000000000000000000000 : Int) = (-48600062044947224901325381876153301613892762537890291963501997256342639819033587668011236610689586190289540057507970552553640960902496666158736707236679281142192727559286389 : Int) * 300306358315680988144996607679996860723352535025795822773148191808938212951631544921720898918668818755343436595217778412332712909757779227518098954391608360960 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G018082E2LogY * q11EdgeS002G018082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G018082E2LogY) * q11EdgeS002G018082E2LogP6) / ((1 : Rat) - (q11EdgeS002G018082E2LogY ^ 2))))) + ((q11EdgeS002G018082E2LogUp - q11EdgeS002G018082E2LogDown) / q11EdgeS002G018082E2LogDown)) + ((q11EdgeS002G018082E2LogK : Rat) * L2.lo)) = N3.frac (-48600062044947224901325381876153301613892762537890291963501997256342639819033587668011236610689586190289540057507970552553640960902496666158736707236679281142192727559286389) (28639446097915743650912915008544622490248921873645384099306887799161740584529070369884576694361574054273933085939195481522818842864778445007142920912896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (28639446097915743650912915008544622490248921873645384099306887799161740584529070369884576694361574054273933085939195481522818842864778445007142920912896000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1865829847057 : Int) * 28639446097915743650912915008544622490248921873645384099306887799161740584529070369884576694361574054273933085939195481522818842864778445007142920912896000000000000000000000 ≤ (-48600062048224453865291807196814786758906977862799942904635778454098485547811698953863601859810672084418099977835841900710471087359911764109033887840682474383792401584705931 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13457542619653048612275037468805876870946072947843857541875024346932957113484947225029333228603994532385092525790714887025999656612177032994389334468065981539699859908460544 rfl
  have hInt115 : (-48600062048224453865291807196814786758906977862799942904635778454098485547811698953863601859810672084418099977835841900710471087359911764109033887840682474383792401584705931 : Int) * 1099511627776 < ((-1865829847057 : Int)+1) * 28639446097915743650912915008544622490248921873645384099306887799161740584529070369884576694361574054273933085939195481522818842864778445007142920912896000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15181903478262695038637877539738745619302848925801526557431863452228783471044123144855243465757579521888840560148480594496819186252601412012753586444830018460300140091539455 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G018082E2LogY * q11EdgeS002G018082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G018082E2LogY) * q11EdgeS002G018082E2LogP6) / ((1 : Rat) - (q11EdgeS002G018082E2LogY ^ 2))))) + ((q11EdgeS002G018082E2LogK : Rat) * L2.hi))) = N3.frac (-1865829847057) 1099511627776 := root129_rdn_cert (-1865829847057 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (28639446097915743650912915008544622490248921873645384099306887799161740584529070369884576694361574054273933085939195481522818842864778445007142920912896000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1865829846930 : Int)-1) * 28639446097915743650912915008544622490248921873645384099306887799161740584529070369884576694361574054273933085939195481522818842864778445007142920912896000000000000000000000 < (-48600062044947224901325381876153301613892762537890291963501997256342639819033587668011236610689586190289540057507970552553640960902496666158736707236679281142192727559286389 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8238687047647702329700043256406745650356943286499580755560057120911790889232635300393574517050982704320221330479993888659224148299827150945387162416309607379726885648859135 rfl
  have hInt119 : (-48600062044947224901325381876153301613892762537890291963501997256342639819033587668011236610689586190289540057507970552553640960902496666158736707236679281142192727559286389 : Int) * 1099511627776 ≤ (-1865829846930 : Int) * 28639446097915743650912915008544622490248921873645384099306887799161740584529070369884576694361574054273933085939195481522818842864778445007142920912896000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20400759050268041321212871752137876839891978587145803343746830678249949695296435069491002177310591349953711755459201592863594694564951294061755758496586392620273114351140864 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G018082E2LogY * q11EdgeS002G018082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G018082E2LogY) * q11EdgeS002G018082E2LogP6) / ((1 : Rat) - (q11EdgeS002G018082E2LogY ^ 2))))) + ((q11EdgeS002G018082E2LogUp - q11EdgeS002G018082E2LogDown) / q11EdgeS002G018082E2LogDown)) + ((q11EdgeS002G018082E2LogK : Rat) * L2.lo))) = N3.frac (-1865829846930) 1099511627776 := root129_rup_cert (-1865829846930 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G018082E2LogPositive.lo = N3.frac (-1865829847057) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G018082E2LogPositive.hi = N3.frac (-932914923465) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1865829847057 : Int) * 1099511627776 = (-1865829847057 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G018082E2LogY * q11EdgeS002G018082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G018082E2LogY) * q11EdgeS002G018082E2LogP6) / ((1 : Rat) - (q11EdgeS002G018082E2LogY ^ 2))))) + ((q11EdgeS002G018082E2LogK : Rat) * L2.hi))) = q11EdgeS002G018082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1865829846930 : Int) * 549755813888 = (-932914923465 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G018082E2LogY * q11EdgeS002G018082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G018082E2LogY) * q11EdgeS002G018082E2LogP6) / ((1 : Rat) - (q11EdgeS002G018082E2LogY ^ 2))))) + ((q11EdgeS002G018082E2LogUp - q11EdgeS002G018082E2LogDown) / q11EdgeS002G018082E2LogDown)) + ((q11EdgeS002G018082E2LogK : Rat) * L2.lo))) = q11EdgeS002G018082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G018082E2LogValue : QI := ⟨((-1865829847057 : Rat) / 1099511627776), ((-932914923465 : Rat) / 549755813888)⟩
theorem q11EdgeS002G018082E2LogValue_exact : logI q11EdgeS002G018082E2LogArgument = q11EdgeS002G018082E2LogValue := by
  refine q11LogI082_exact q11EdgeS002G018082E2LogArgument q11EdgeS002G018082E2LogK q11EdgeS002G018082E2LogPositive q11EdgeS002G018082E2LogValue q11EdgeS002G018082E2LogK_exact q11EdgeS002G018082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082E2LogArgument = N3.frac (1131256113537405641931228585867747515041) (6173654601676642407004213614276025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6173654601676642407004213614276025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6173654601676642407004213614276024999999 rfl
  have hInt7 : (0 : Int) * 6173654601676642407004213614276025000000 < (1131256113537405641931228585867747515041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1131256113537405641931228585867747515040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G018082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G018082E2LogPositive.lo = N3.frac (-1865829847057) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G018082E2LogPositive.hi = N3.frac (-932914923465) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G018082E2LogValue.lo = N3.frac (-1865829847057) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G018082E2LogValue.hi = N3.frac (-932914923465) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1865829847057 : Int) * 1099511627776 = (-1865829847057 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G018082E2LogPositive.lo = q11EdgeS002G018082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-932914923465 : Int) * 549755813888 = (-932914923465 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G018082E2LogPositive.hi = q11EdgeS002G018082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G018082E2AtanMagnitude : Rat := ((30787555005796186321 : Rat) / 13541882081250000000)
def q11EdgeS002G018082E2AtanReduced : Rat := ((13541882081250000000 : Rat) / 30787555005796186321)
def q11EdgeS002G018082E2AtanRatio : Rat := ((-3703790843296186321 : Rat) / 75116992092842372642)
def q11EdgeS002G018082E2AtanDown : Rat := ((-27106790259 : Rat) / 549755813888)
def q11EdgeS002G018082E2AtanUp : Rat := ((-54213580517 : Rat) / 1099511627776)
def q11EdgeS002G018082E2AtanIndex : Nat := 2
theorem q11EdgeS002G018082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G018082E2AtanArgument = q11EdgeS002G018082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS002G018082E2AtanArgument = N3.frac (30787555005796186321) (13541882081250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13541882081250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13541882081249999999 rfl
  have hInt5 : (0 : Int) * 13541882081250000000 ≤ (30787555005796186321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30787555005796186321 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G018082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G018082E2AtanMagnitude = N3.frac (30787555005796186321) (13541882081250000000) := rfl
  have hInt8 : (13541882081250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13541882081250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (30787555005796186321 : Int) * 13541882081250000000 = (30787555005796186321 : Int) * 13541882081250000000 := rfl
  have hBridge11 : q11EdgeS002G018082E2AtanArgument = q11EdgeS002G018082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G018082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS002G018082E2AtanMagnitude = q11EdgeS002G018082E2AtanReduced := by
  have hBridge1 : q11EdgeS002G018082E2AtanMagnitude = N3.frac (30787555005796186321) (13541882081250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13541882081250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13541882081249999999 rfl
  have hInt5 : (1 : Int) * 13541882081250000000 < (30787555005796186321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17245672924546186320 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G018082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (13541882081250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30787555005796186321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (30787555005796186321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 13541882081250000000 * (30787555005796186321 : Int) = (13541882081250000000 : Int) * 1 * (30787555005796186321 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G018082E2AtanMagnitude) = N3.frac (13541882081250000000) (30787555005796186321) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G018082E2AtanReduced = N3.frac (13541882081250000000) (30787555005796186321) := rfl
  have hInt14 : (30787555005796186321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (30787555005796186321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (13541882081250000000 : Int) * 30787555005796186321 = (13541882081250000000 : Int) * 30787555005796186321 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G018082E2AtanMagnitude) = q11EdgeS002G018082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G018082E2AtanIndex_exact : atIdx q11EdgeS002G018082E2AtanReduced = q11EdgeS002G018082E2AtanIndex := by
  have hBridge1 : q11EdgeS002G018082E2AtanReduced = N3.frac (13541882081250000000) (30787555005796186321) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (30787555005796186321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30787555005796186320 rfl
  have hInt12 : (1 : Int) * 30787555005796186321 ≤ (13541882081250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77547501644203813679 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G018082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (30787555005796186321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30787555005796186320 rfl
  have hInt24 : (3 : Int) * 30787555005796186321 ≤ (13541882081250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15972391632611441037 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS002G018082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (30787555005796186321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30787555005796186320 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (13541882081250000000 : Int) * 8 < (5 : Int) * 30787555005796186321 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45602718378980931604 rfl
  have hBridge37 : q11EdgeS002G018082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS002G018082E2AtanIndex]
theorem q11EdgeS002G018082E2AtanRatio_exact : (q11EdgeS002G018082E2AtanReduced - (q11EdgeS002G018082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS002G018082E2AtanReduced * ((q11EdgeS002G018082E2AtanIndex : Rat) / 4)) = q11EdgeS002G018082E2AtanRatio := by
  have hBridge1 : q11EdgeS002G018082E2AtanReduced = N3.frac (13541882081250000000) (30787555005796186321) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS002G018082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS002G018082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS002G018082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G018082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (30787555005796186321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (61575110011592372642 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((13541882081250000000 : Int) * 2 - (1 : Int) * 30787555005796186321) * (61575110011592372642 : Int) = (-3703790843296186321 : Int) * 30787555005796186321 * 2 := rfl
  have hBridge16 : (q11EdgeS002G018082E2AtanReduced - ((q11EdgeS002G018082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-3703790843296186321) (61575110011592372642) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (30787555005796186321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30787555005796186321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13541882081250000000 : Int) * (1 : Int) * (30787555005796186321 : Int) = (6770941040625000000 : Int) * 30787555005796186321 * 2 := rfl
  have hBridge22 : (q11EdgeS002G018082E2AtanReduced * ((q11EdgeS002G018082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (6770941040625000000) (30787555005796186321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (30787555005796186321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30787555005796186321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 30787555005796186321 + (6770941040625000000 : Int) * 1) * (30787555005796186321 : Int) = (37558496046421186321 : Int) * 1 * 30787555005796186321 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G018082E2AtanReduced * ((q11EdgeS002G018082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (37558496046421186321) (30787555005796186321) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (61575110011592372642 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (30787555005796186321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (75116992092842372642 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37558496046421186321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-3703790843296186321 : Int) * 30787555005796186321 * (75116992092842372642 : Int) = (-3703790843296186321 : Int) * 61575110011592372642 * (37558496046421186321 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G018082E2AtanReduced - ((q11EdgeS002G018082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G018082E2AtanReduced * ((q11EdgeS002G018082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-3703790843296186321) (75116992092842372642) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G018082E2AtanRatio = N3.frac (-3703790843296186321) (75116992092842372642) := rfl
  have hInt35 : (75116992092842372642 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (75116992092842372642 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-3703790843296186321 : Int) * 75116992092842372642 = (-3703790843296186321 : Int) * 75116992092842372642 := rfl
  have hBridge38 : ((q11EdgeS002G018082E2AtanReduced - ((q11EdgeS002G018082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G018082E2AtanReduced * ((q11EdgeS002G018082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G018082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G018082E2AtanDown_exact : rdn q11EdgeS002G018082E2AtanRatio = q11EdgeS002G018082E2AtanDown := by
  have hBridge1 : q11EdgeS002G018082E2AtanRatio = N3.frac (-3703790843296186321) (75116992092842372642) := rfl
  have hInt2 : 0 < (75116992092842372642 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-54213580518 : Int) * 75116992092842372642 ≤ (-3703790843296186321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40845741613532536460 rfl
  have hInt4 : (-3703790843296186321 : Int) * 1099511627776 < ((-54213580518 : Int)+1) * 75116992092842372642 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34271250479309836181 rfl
  have hBridge5 : (rdn q11EdgeS002G018082E2AtanRatio) = N3.frac (-54213580518) 1099511627776 := root129_rdn_cert (-54213580518 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G018082E2AtanDown = N3.frac (-27106790259) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-54213580518 : Int) * 549755813888 = (-27106790259 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G018082E2AtanRatio) = q11EdgeS002G018082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G018082E2AtanUp_exact : rup q11EdgeS002G018082E2AtanRatio = q11EdgeS002G018082E2AtanUp := by
  have hBridge1 : q11EdgeS002G018082E2AtanRatio = N3.frac (-3703790843296186321) (75116992092842372642) := rfl
  have hInt2 : 0 < (75116992092842372642 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-54213580517 : Int)-1) * 75116992092842372642 < (-3703790843296186321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40845741613532536459 rfl
  have hInt4 : (-3703790843296186321 : Int) * 1099511627776 ≤ (-54213580517 : Int) * 75116992092842372642 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34271250479309836182 rfl
  have hBridge5 : (rup q11EdgeS002G018082E2AtanRatio) = N3.frac (-54213580517) 1099511627776 := root129_rup_cert (-54213580517 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G018082E2AtanUp = N3.frac (-54213580517) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-54213580517 : Int) * 1099511627776 = (-54213580517 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G018082E2AtanRatio) = q11EdgeS002G018082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G018082E2AtanH0 : Rat := ((970079796559559709824563499204450046944269086949933990524769255018963773216703709029954274733051911922968052404829166213 : Rat) / (385 * 2 ^ 390))
def q11EdgeS002G018082E2AtanH1 : Rat := ((3207646538325721035539739312084360746752971424118755127394011560529760378159910661521829603013001 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS002G018082E2AtanH2 : Rat := ((2122053380850588978828938576102216866635778813745636540290233459692914613 : Rat) / (385 * 2 ^ 234))
def q11EdgeS002G018082E2AtanH3 : Rat := ((1002886196660723661687496914616135681842584298231 : Rat) / (77 * 2 ^ 156))
def q11EdgeS002G018082E2AtanH4 : Rat := ((3317933001236921474858255 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G018082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G018082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G018082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G018082E2AtanP1 : Rat := ((734778078145417287081 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G018082E2AtanP2 : Rat := ((539898824123072953439849008017997969500561 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G018082E2AtanP3 : Rat := ((396705820382122202484514970467940207101771113047496161127552441 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G018082E2AtanP4 : Rat := ((291490740289476861671909420201374590910740026843820796915261949493119123971779314721 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G018082E2AtanP5 : Rat := ((214181005947086764706885540202711372658281376199257067063530039291031990276784357195588947789161106419401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G018082E2AtanP6 : Rat := ((157375507925052603499668474955136666207659186999317929759700831745624385840941506639474268654403153094728089563627627205058481 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G018082E2AtanH6_exact : hsum (-q11EdgeS002G018082E2AtanDown ^ 2) 6 0 = q11EdgeS002G018082E2AtanH6 := by
  have hBridge1 : q11EdgeS002G018082E2AtanDown = N3.frac (-27106790259) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27106790259 : Int) * (-27106790259 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (734778078145417287081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G018082E2AtanDown * q11EdgeS002G018082E2AtanDown) = N3.frac (734778078145417287081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082E2AtanDown ^ 2) = (q11EdgeS002G018082E2AtanDown * q11EdgeS002G018082E2AtanDown) := pow_two q11EdgeS002G018082E2AtanDown
  have hBridge8 : (q11EdgeS002G018082E2AtanDown ^ 2) = N3.frac (734778078145417287081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082E2AtanDown ^ 2)) = N3.frac (-734778078145417287081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (734778078145417287081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G018082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G018082E2AtanH5_exact : hsum (-q11EdgeS002G018082E2AtanDown ^ 2) 5 1 = q11EdgeS002G018082E2AtanH5 := by
  have hBridge1 : q11EdgeS002G018082E2AtanDown = N3.frac (-27106790259) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27106790259 : Int) * (-27106790259 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (734778078145417287081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G018082E2AtanDown * q11EdgeS002G018082E2AtanDown) = N3.frac (734778078145417287081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082E2AtanDown ^ 2) = (q11EdgeS002G018082E2AtanDown * q11EdgeS002G018082E2AtanDown) := pow_two q11EdgeS002G018082E2AtanDown
  have hBridge8 : (q11EdgeS002G018082E2AtanDown ^ 2) = N3.frac (734778078145417287081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082E2AtanDown ^ 2)) = N3.frac (-734778078145417287081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (734778078145417287081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-734778078145417287081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G018082E2AtanDown ^ 2)) * q11EdgeS002G018082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G018082E2AtanDown ^ 2)) * q11EdgeS002G018082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G018082E2AtanDown ^ 2)) * q11EdgeS002G018082E2AtanH6)) = q11EdgeS002G018082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082E2AtanDown ^ 2) 5 0 q11EdgeS002G018082E2AtanH6 q11EdgeS002G018082E2AtanH5 q11EdgeS002G018082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3ab4070b36db6dfd : q11EdgeS002G018082E2AtanH4 = N3.frac (3317933001236921474858255) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G018082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082E2AtanH4_exact : hsum (-q11EdgeS002G018082E2AtanDown ^ 2) 4 2 = q11EdgeS002G018082E2AtanH4 := by
  have hBridge1 : q11EdgeS002G018082E2AtanDown = N3.frac (-27106790259) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27106790259 : Int) * (-27106790259 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (734778078145417287081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G018082E2AtanDown * q11EdgeS002G018082E2AtanDown) = N3.frac (734778078145417287081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082E2AtanDown ^ 2) = (q11EdgeS002G018082E2AtanDown * q11EdgeS002G018082E2AtanDown) := pow_two q11EdgeS002G018082E2AtanDown
  have hBridge8 : (q11EdgeS002G018082E2AtanDown ^ 2) = N3.frac (734778078145417287081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082E2AtanDown ^ 2)) = N3.frac (-734778078145417287081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (734778078145417287081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082E2AtanH4 = N3.frac (3317933001236921474858255) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3ab4070b36db6dfd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-734778078145417287081 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-734778078145417287081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G018082E2AtanDown ^ 2)) * q11EdgeS002G018082E2AtanH5) = N3.frac (-734778078145417287081) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-734778078145417287081 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3317933001236921474858255 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G018082E2AtanDown ^ 2)) * q11EdgeS002G018082E2AtanH5)) = N3.frac (3317933001236921474858255) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3317933001236921474858255 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3317933001236921474858255 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G018082E2AtanDown ^ 2)) * q11EdgeS002G018082E2AtanH5)) = q11EdgeS002G018082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082E2AtanDown ^ 2) 4 1 q11EdgeS002G018082E2AtanH5 q11EdgeS002G018082E2AtanH4 q11EdgeS002G018082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_11a2a41aeaf62606 : q11EdgeS002G018082E2AtanH3 = N3.frac (1002886196660723661687496914616135681842584298231) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G018082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082E2AtanH3_exact : hsum (-q11EdgeS002G018082E2AtanDown ^ 2) 3 3 = q11EdgeS002G018082E2AtanH3 := by
  have hBridge1 : q11EdgeS002G018082E2AtanDown = N3.frac (-27106790259) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27106790259 : Int) * (-27106790259 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (734778078145417287081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G018082E2AtanDown * q11EdgeS002G018082E2AtanDown) = N3.frac (734778078145417287081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082E2AtanDown ^ 2) = (q11EdgeS002G018082E2AtanDown * q11EdgeS002G018082E2AtanDown) := pow_two q11EdgeS002G018082E2AtanDown
  have hBridge8 : (q11EdgeS002G018082E2AtanDown ^ 2) = N3.frac (734778078145417287081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082E2AtanDown ^ 2)) = N3.frac (-734778078145417287081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (734778078145417287081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082E2AtanH3 = N3.frac (1002886196660723661687496914616135681842584298231) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_11a2a41aeaf62606
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082E2AtanH4 = N3.frac (3317933001236921474858255) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3ab4070b36db6dfd
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-734778078145417287081 : Int) * (3317933001236921474858255 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-270882714896013511076629696615556310124189295 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082E2AtanDown ^ 2)) * q11EdgeS002G018082E2AtanH4) = N3.frac (-270882714896013511076629696615556310124189295) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-270882714896013511076629696615556310124189295 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1002886196660723661687496914616135681842584298231 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G018082E2AtanDown ^ 2)) * q11EdgeS002G018082E2AtanH4)) = N3.frac (1002886196660723661687496914616135681842584298231) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1002886196660723661687496914616135681842584298231 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1002886196660723661687496914616135681842584298231 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G018082E2AtanDown ^ 2)) * q11EdgeS002G018082E2AtanH4)) = q11EdgeS002G018082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082E2AtanDown ^ 2) 3 2 q11EdgeS002G018082E2AtanH4 q11EdgeS002G018082E2AtanH3 q11EdgeS002G018082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_87863eb461e5c299 : q11EdgeS002G018082E2AtanH2 = N3.frac (2122053380850588978828938576102216866635778813745636540290233459692914613) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G018082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082E2AtanH2_exact : hsum (-q11EdgeS002G018082E2AtanDown ^ 2) 2 4 = q11EdgeS002G018082E2AtanH2 := by
  have hBridge1 : q11EdgeS002G018082E2AtanDown = N3.frac (-27106790259) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27106790259 : Int) * (-27106790259 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (734778078145417287081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G018082E2AtanDown * q11EdgeS002G018082E2AtanDown) = N3.frac (734778078145417287081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082E2AtanDown ^ 2) = (q11EdgeS002G018082E2AtanDown * q11EdgeS002G018082E2AtanDown) := pow_two q11EdgeS002G018082E2AtanDown
  have hBridge8 : (q11EdgeS002G018082E2AtanDown ^ 2) = N3.frac (734778078145417287081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082E2AtanDown ^ 2)) = N3.frac (-734778078145417287081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (734778078145417287081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082E2AtanH2 = N3.frac (2122053380850588978828938576102216866635778813745636540290233459692914613) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_87863eb461e5c299
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082E2AtanH3 = N3.frac (1002886196660723661687496914616135681842584298231) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_11a2a41aeaf62606
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-734778078145417287081 : Int) * (1002886196660723661687496914616135681842584298231 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-736898792180933540193245895821394543832549936568503739964800247453711 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082E2AtanDown ^ 2)) * q11EdgeS002G018082E2AtanH3) = N3.frac (-736898792180933540193245895821394543832549936568503739964800247453711) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-736898792180933540193245895821394543832549936568503739964800247453711 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2122053380850588978828938576102216866635778813745636540290233459692914613 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G018082E2AtanDown ^ 2)) * q11EdgeS002G018082E2AtanH3)) = N3.frac (2122053380850588978828938576102216866635778813745636540290233459692914613) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2122053380850588978828938576102216866635778813745636540290233459692914613 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2122053380850588978828938576102216866635778813745636540290233459692914613 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G018082E2AtanDown ^ 2)) * q11EdgeS002G018082E2AtanH3)) = q11EdgeS002G018082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082E2AtanDown ^ 2) 2 3 q11EdgeS002G018082E2AtanH3 q11EdgeS002G018082E2AtanH2 q11EdgeS002G018082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_906224fe7305667f : q11EdgeS002G018082E2AtanH1 = N3.frac (3207646538325721035539739312084360746752971424118755127394011560529760378159910661521829603013001) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G018082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082E2AtanH1_exact : hsum (-q11EdgeS002G018082E2AtanDown ^ 2) 1 5 = q11EdgeS002G018082E2AtanH1 := by
  have hBridge1 : q11EdgeS002G018082E2AtanDown = N3.frac (-27106790259) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27106790259 : Int) * (-27106790259 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (734778078145417287081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G018082E2AtanDown * q11EdgeS002G018082E2AtanDown) = N3.frac (734778078145417287081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082E2AtanDown ^ 2) = (q11EdgeS002G018082E2AtanDown * q11EdgeS002G018082E2AtanDown) := pow_two q11EdgeS002G018082E2AtanDown
  have hBridge8 : (q11EdgeS002G018082E2AtanDown ^ 2) = N3.frac (734778078145417287081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082E2AtanDown ^ 2)) = N3.frac (-734778078145417287081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (734778078145417287081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082E2AtanH1 = N3.frac (3207646538325721035539739312084360746752971424118755127394011560529760378159910661521829603013001) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_906224fe7305667f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082E2AtanH2 = N3.frac (2122053380850588978828938576102216866635778813745636540290233459692914613) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_87863eb461e5c299
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-734778078145417287081 : Int) * (2122053380850588978828938576102216866635778813745636540290233459692914613 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-1559238304903381020716266903230746032917391318893234136385494161374918771626930220380241014653 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082E2AtanDown ^ 2)) * q11EdgeS002G018082E2AtanH2) = N3.frac (-1559238304903381020716266903230746032917391318893234136385494161374918771626930220380241014653) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-1559238304903381020716266903230746032917391318893234136385494161374918771626930220380241014653 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3207646538325721035539739312084360746752971424118755127394011560529760378159910661521829603013001 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G018082E2AtanDown ^ 2)) * q11EdgeS002G018082E2AtanH2)) = N3.frac (3207646538325721035539739312084360746752971424118755127394011560529760378159910661521829603013001) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3207646538325721035539739312084360746752971424118755127394011560529760378159910661521829603013001 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3207646538325721035539739312084360746752971424118755127394011560529760378159910661521829603013001 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G018082E2AtanDown ^ 2)) * q11EdgeS002G018082E2AtanH2)) = q11EdgeS002G018082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082E2AtanDown ^ 2) 1 4 q11EdgeS002G018082E2AtanH2 q11EdgeS002G018082E2AtanH1 q11EdgeS002G018082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3a04b88928e5338f : q11EdgeS002G018082E2AtanH0 = N3.frac (970079796559559709824563499204450046944269086949933990524769255018963773216703709029954274733051911922968052404829166213) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G018082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082E2AtanH0_exact : hsum (-q11EdgeS002G018082E2AtanDown ^ 2) 0 6 = q11EdgeS002G018082E2AtanH0 := by
  have hBridge1 : q11EdgeS002G018082E2AtanDown = N3.frac (-27106790259) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27106790259 : Int) * (-27106790259 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (734778078145417287081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G018082E2AtanDown * q11EdgeS002G018082E2AtanDown) = N3.frac (734778078145417287081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G018082E2AtanDown ^ 2) = (q11EdgeS002G018082E2AtanDown * q11EdgeS002G018082E2AtanDown) := pow_two q11EdgeS002G018082E2AtanDown
  have hBridge8 : (q11EdgeS002G018082E2AtanDown ^ 2) = N3.frac (734778078145417287081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G018082E2AtanDown ^ 2)) = N3.frac (-734778078145417287081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (734778078145417287081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G018082E2AtanH0 = N3.frac (970079796559559709824563499204450046944269086949933990524769255018963773216703709029954274733051911922968052404829166213) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3a04b88928e5338f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G018082E2AtanH1 = N3.frac (3207646538325721035539739312084360746752971424118755127394011560529760378159910661521829603013001) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_906224fe7305667f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-734778078145417287081 : Int) * (3207646538325721035539739312084360746752971424118755127394011560529760378159910661521829603013001 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-785636119600257965992048863088597212895688674334615373476694461650811232987560435293245787312409466507261276330780027 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G018082E2AtanDown ^ 2)) * q11EdgeS002G018082E2AtanH1) = N3.frac (-785636119600257965992048863088597212895688674334615373476694461650811232987560435293245787312409466507261276330780027) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-785636119600257965992048863088597212895688674334615373476694461650811232987560435293245787312409466507261276330780027 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970079796559559709824563499204450046944269086949933990524769255018963773216703709029954274733051911922968052404829166213 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G018082E2AtanDown ^ 2)) * q11EdgeS002G018082E2AtanH1)) = N3.frac (970079796559559709824563499204450046944269086949933990524769255018963773216703709029954274733051911922968052404829166213) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970079796559559709824563499204450046944269086949933990524769255018963773216703709029954274733051911922968052404829166213 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970079796559559709824563499204450046944269086949933990524769255018963773216703709029954274733051911922968052404829166213 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G018082E2AtanDown ^ 2)) * q11EdgeS002G018082E2AtanH1)) = q11EdgeS002G018082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G018082E2AtanDown ^ 2) 0 5 q11EdgeS002G018082E2AtanH1 q11EdgeS002G018082E2AtanH0 q11EdgeS002G018082E2AtanH1_exact hBridge33
theorem q11EdgeS002G018082E2AtanP0_exact : (q11EdgeS002G018082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G018082E2AtanP0 := by
  have hBridge1 : q11EdgeS002G018082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G018082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2484a57e701437be : q11EdgeS002G018082E2AtanP1 = N3.frac (734778078145417287081) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G018082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082E2AtanP1_exact : (q11EdgeS002G018082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G018082E2AtanP1 := by
  have hBridge1 : q11EdgeS002G018082E2AtanP1 = N3.frac (734778078145417287081) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2484a57e701437be
  have hBridge2 : q11EdgeS002G018082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G018082E2AtanDown = N3.frac (-27106790259) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27106790259 : Int) * (-27106790259 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (734778078145417287081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G018082E2AtanDown * q11EdgeS002G018082E2AtanDown) = N3.frac (734778078145417287081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082E2AtanDown ^ 2) = (q11EdgeS002G018082E2AtanDown * q11EdgeS002G018082E2AtanDown) := pow_two q11EdgeS002G018082E2AtanDown
  have hBridge10 : (q11EdgeS002G018082E2AtanDown ^ 2) = N3.frac (734778078145417287081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (734778078145417287081 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (734778078145417287081 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082E2AtanP0 * (q11EdgeS002G018082E2AtanDown ^ 2)) = N3.frac (734778078145417287081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (734778078145417287081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (734778078145417287081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082E2AtanP0 * (q11EdgeS002G018082E2AtanDown ^ 2)) = q11EdgeS002G018082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082E2AtanDown ^ 2) 0 q11EdgeS002G018082E2AtanP0 q11EdgeS002G018082E2AtanP1 q11EdgeS002G018082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d1f89a86aa081f79 : q11EdgeS002G018082E2AtanP2 = N3.frac (539898824123072953439849008017997969500561) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G018082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082E2AtanP2_exact : (q11EdgeS002G018082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G018082E2AtanP2 := by
  have hBridge1 : q11EdgeS002G018082E2AtanP2 = N3.frac (539898824123072953439849008017997969500561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d1f89a86aa081f79
  have hBridge2 : q11EdgeS002G018082E2AtanP1 = N3.frac (734778078145417287081) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2484a57e701437be
  have hBridge3 : q11EdgeS002G018082E2AtanDown = N3.frac (-27106790259) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27106790259 : Int) * (-27106790259 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (734778078145417287081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G018082E2AtanDown * q11EdgeS002G018082E2AtanDown) = N3.frac (734778078145417287081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082E2AtanDown ^ 2) = (q11EdgeS002G018082E2AtanDown * q11EdgeS002G018082E2AtanDown) := pow_two q11EdgeS002G018082E2AtanDown
  have hBridge10 : (q11EdgeS002G018082E2AtanDown ^ 2) = N3.frac (734778078145417287081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (734778078145417287081 : Int) * (734778078145417287081 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (539898824123072953439849008017997969500561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082E2AtanP1 * (q11EdgeS002G018082E2AtanDown ^ 2)) = N3.frac (539898824123072953439849008017997969500561) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (539898824123072953439849008017997969500561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (539898824123072953439849008017997969500561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082E2AtanP1 * (q11EdgeS002G018082E2AtanDown ^ 2)) = q11EdgeS002G018082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082E2AtanDown ^ 2) 1 q11EdgeS002G018082E2AtanP1 q11EdgeS002G018082E2AtanP2 q11EdgeS002G018082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_893f3f805ffa162f : q11EdgeS002G018082E2AtanP3 = N3.frac (396705820382122202484514970467940207101771113047496161127552441) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G018082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082E2AtanP3_exact : (q11EdgeS002G018082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G018082E2AtanP3 := by
  have hBridge1 : q11EdgeS002G018082E2AtanP3 = N3.frac (396705820382122202484514970467940207101771113047496161127552441) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_893f3f805ffa162f
  have hBridge2 : q11EdgeS002G018082E2AtanP2 = N3.frac (539898824123072953439849008017997969500561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d1f89a86aa081f79
  have hBridge3 : q11EdgeS002G018082E2AtanDown = N3.frac (-27106790259) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27106790259 : Int) * (-27106790259 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (734778078145417287081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G018082E2AtanDown * q11EdgeS002G018082E2AtanDown) = N3.frac (734778078145417287081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082E2AtanDown ^ 2) = (q11EdgeS002G018082E2AtanDown * q11EdgeS002G018082E2AtanDown) := pow_two q11EdgeS002G018082E2AtanDown
  have hBridge10 : (q11EdgeS002G018082E2AtanDown ^ 2) = N3.frac (734778078145417287081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (539898824123072953439849008017997969500561 : Int) * (734778078145417287081 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (396705820382122202484514970467940207101771113047496161127552441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082E2AtanP2 * (q11EdgeS002G018082E2AtanDown ^ 2)) = N3.frac (396705820382122202484514970467940207101771113047496161127552441) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (396705820382122202484514970467940207101771113047496161127552441 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (396705820382122202484514970467940207101771113047496161127552441 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082E2AtanP2 * (q11EdgeS002G018082E2AtanDown ^ 2)) = q11EdgeS002G018082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082E2AtanDown ^ 2) 2 q11EdgeS002G018082E2AtanP2 q11EdgeS002G018082E2AtanP3 q11EdgeS002G018082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c4b31b58e0608ae4 : q11EdgeS002G018082E2AtanP4 = N3.frac (291490740289476861671909420201374590910740026843820796915261949493119123971779314721) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G018082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082E2AtanP4_exact : (q11EdgeS002G018082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G018082E2AtanP4 := by
  have hBridge1 : q11EdgeS002G018082E2AtanP4 = N3.frac (291490740289476861671909420201374590910740026843820796915261949493119123971779314721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c4b31b58e0608ae4
  have hBridge2 : q11EdgeS002G018082E2AtanP3 = N3.frac (396705820382122202484514970467940207101771113047496161127552441) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_893f3f805ffa162f
  have hBridge3 : q11EdgeS002G018082E2AtanDown = N3.frac (-27106790259) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27106790259 : Int) * (-27106790259 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (734778078145417287081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G018082E2AtanDown * q11EdgeS002G018082E2AtanDown) = N3.frac (734778078145417287081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082E2AtanDown ^ 2) = (q11EdgeS002G018082E2AtanDown * q11EdgeS002G018082E2AtanDown) := pow_two q11EdgeS002G018082E2AtanDown
  have hBridge10 : (q11EdgeS002G018082E2AtanDown ^ 2) = N3.frac (734778078145417287081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (396705820382122202484514970467940207101771113047496161127552441 : Int) * (734778078145417287081 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (291490740289476861671909420201374590910740026843820796915261949493119123971779314721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082E2AtanP3 * (q11EdgeS002G018082E2AtanDown ^ 2)) = N3.frac (291490740289476861671909420201374590910740026843820796915261949493119123971779314721) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (291490740289476861671909420201374590910740026843820796915261949493119123971779314721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (291490740289476861671909420201374590910740026843820796915261949493119123971779314721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082E2AtanP3 * (q11EdgeS002G018082E2AtanDown ^ 2)) = q11EdgeS002G018082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082E2AtanDown ^ 2) 3 q11EdgeS002G018082E2AtanP3 q11EdgeS002G018082E2AtanP4 q11EdgeS002G018082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5a5a9d591fd9a636 : q11EdgeS002G018082E2AtanP5 = N3.frac (214181005947086764706885540202711372658281376199257067063530039291031990276784357195588947789161106419401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G018082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082E2AtanP5_exact : (q11EdgeS002G018082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G018082E2AtanP5 := by
  have hBridge1 : q11EdgeS002G018082E2AtanP5 = N3.frac (214181005947086764706885540202711372658281376199257067063530039291031990276784357195588947789161106419401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5a5a9d591fd9a636
  have hBridge2 : q11EdgeS002G018082E2AtanP4 = N3.frac (291490740289476861671909420201374590910740026843820796915261949493119123971779314721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c4b31b58e0608ae4
  have hBridge3 : q11EdgeS002G018082E2AtanDown = N3.frac (-27106790259) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27106790259 : Int) * (-27106790259 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (734778078145417287081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G018082E2AtanDown * q11EdgeS002G018082E2AtanDown) = N3.frac (734778078145417287081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082E2AtanDown ^ 2) = (q11EdgeS002G018082E2AtanDown * q11EdgeS002G018082E2AtanDown) := pow_two q11EdgeS002G018082E2AtanDown
  have hBridge10 : (q11EdgeS002G018082E2AtanDown ^ 2) = N3.frac (734778078145417287081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (291490740289476861671909420201374590910740026843820796915261949493119123971779314721 : Int) * (734778078145417287081 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (214181005947086764706885540202711372658281376199257067063530039291031990276784357195588947789161106419401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082E2AtanP4 * (q11EdgeS002G018082E2AtanDown ^ 2)) = N3.frac (214181005947086764706885540202711372658281376199257067063530039291031990276784357195588947789161106419401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (214181005947086764706885540202711372658281376199257067063530039291031990276784357195588947789161106419401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (214181005947086764706885540202711372658281376199257067063530039291031990276784357195588947789161106419401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082E2AtanP4 * (q11EdgeS002G018082E2AtanDown ^ 2)) = q11EdgeS002G018082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082E2AtanDown ^ 2) 4 q11EdgeS002G018082E2AtanP4 q11EdgeS002G018082E2AtanP5 q11EdgeS002G018082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_28b2ebc498f098d4 : q11EdgeS002G018082E2AtanP6 = N3.frac (157375507925052603499668474955136666207659186999317929759700831745624385840941506639474268654403153094728089563627627205058481) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G018082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082E2AtanP6_exact : (q11EdgeS002G018082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G018082E2AtanP6 := by
  have hBridge1 : q11EdgeS002G018082E2AtanP6 = N3.frac (157375507925052603499668474955136666207659186999317929759700831745624385840941506639474268654403153094728089563627627205058481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_28b2ebc498f098d4
  have hBridge2 : q11EdgeS002G018082E2AtanP5 = N3.frac (214181005947086764706885540202711372658281376199257067063530039291031990276784357195588947789161106419401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5a5a9d591fd9a636
  have hBridge3 : q11EdgeS002G018082E2AtanDown = N3.frac (-27106790259) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27106790259 : Int) * (-27106790259 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (734778078145417287081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G018082E2AtanDown * q11EdgeS002G018082E2AtanDown) = N3.frac (734778078145417287081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G018082E2AtanDown ^ 2) = (q11EdgeS002G018082E2AtanDown * q11EdgeS002G018082E2AtanDown) := pow_two q11EdgeS002G018082E2AtanDown
  have hBridge10 : (q11EdgeS002G018082E2AtanDown ^ 2) = N3.frac (734778078145417287081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (214181005947086764706885540202711372658281376199257067063530039291031990276784357195588947789161106419401 : Int) * (734778078145417287081 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (157375507925052603499668474955136666207659186999317929759700831745624385840941506639474268654403153094728089563627627205058481 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G018082E2AtanP5 * (q11EdgeS002G018082E2AtanDown ^ 2)) = N3.frac (157375507925052603499668474955136666207659186999317929759700831745624385840941506639474268654403153094728089563627627205058481) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (157375507925052603499668474955136666207659186999317929759700831745624385840941506639474268654403153094728089563627627205058481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (157375507925052603499668474955136666207659186999317929759700831745624385840941506639474268654403153094728089563627627205058481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G018082E2AtanP5 * (q11EdgeS002G018082E2AtanDown ^ 2)) = q11EdgeS002G018082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G018082E2AtanDown ^ 2) 5 q11EdgeS002G018082E2AtanP5 q11EdgeS002G018082E2AtanP6 q11EdgeS002G018082E2AtanP5_exact hBridge19
def q11EdgeS002G018082E2AtanSeries : QI := ⟨((-103316234492838587833357932474468792750206630604019611118009304170223130422697506160504885977116772184668052802516657994386766001288110642303375393292327939 : Rat) / (5005 * 2 ^ 507)), ((-103316234490931315079057477646025236480153650551548350409777479515595438943475039138320885789850555922379584912261939703805562584890430725734742685838697469 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS002G018082E2AtanShifted : QI := ⟨((82872669190085319796274597954922037916057732542965379448727189050813587628800345756380158311061193294342965892741546900838882105719161905224813496323860818930040580448621 : Rat) / (477313995361328125 * 2 ^ 507)), ((16574533838053442300098072968278683641363902272979193707225675660638118841562777639821279833877333167404529267915267722335027005969675429149439201696397272279921468825527 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS002G018082E2AtanPositive : QI := ⟨((46254711437718305014281724741859658526955956705785798040516789418226402518530271548027586126680086948390492503997311201303832627981420749797782401978230939914861842079817 : Rat) / (95462799072265625 * 2 ^ 507)), ((231273557188773416776624349091406891557097715575506926321042527300567462730708105340171370567104654608069079417754645465557331826613127958957164417618869865593186843254419 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS002G018082E2AtanValue : QI := ⟨((1271492599119 : Rat) / 1099511627776), ((1271492599121 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f5fb7c9b5aceeb4f : q11EdgeS002G018082E2AtanSeries.lo = N3.frac (-103316234492838587833357932474468792750206630604019611118009304170223130422697506160504885977116772184668052802516657994386766001288110642303375393292327939) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G018082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b0da33c8096b0eb1 : q11EdgeS002G018082E2AtanSeries.hi = N3.frac (-103316234490931315079057477646025236480153650551548350409777479515595438943475039138320885789850555922379584912261939703805562584890430725734742685838697469) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G018082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082E2AtanSeries_exact : atser q11EdgeS002G018082E2AtanRatio = q11EdgeS002G018082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G018082E2AtanRatio q11EdgeS002G018082E2AtanDown q11EdgeS002G018082E2AtanUp q11EdgeS002G018082E2AtanH0 q11EdgeS002G018082E2AtanP6 q11EdgeS002G018082E2AtanSeries
    q11EdgeS002G018082E2AtanDown_exact q11EdgeS002G018082E2AtanUp_exact q11EdgeS002G018082E2AtanH0_exact q11EdgeS002G018082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082E2AtanDown = N3.frac (-27106790259) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G018082E2AtanUp = N3.frac (-54213580517) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G018082E2AtanH0 = N3.frac (970079796559559709824563499204450046944269086949933990524769255018963773216703709029954274733051911922968052404829166213) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3a04b88928e5338f
  have hBridge7 : q11EdgeS002G018082E2AtanP6 = N3.frac (157375507925052603499668474955136666207659186999317929759700831745624385840941506639474268654403153094728089563627627205058481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_28b2ebc498f098d4
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-27106790259 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27106790258 rfl
  have hBridge11 : q11EdgeS002G018082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-27106790259 : Int) * (970079796559559709824563499204450046944269086949933990524769255018963773216703709029954274733051911922968052404829166213 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (-26295749579833374855601344459162140781961006002009294715049813540170734068104429196022334873549301391454836361295424767261640319167 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G018082E2AtanDown * q11EdgeS002G018082E2AtanH0) = N3.frac (-26295749579833374855601344459162140781961006002009294715049813540170734068104429196022334873549301391454836361295424767261640319167) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G018082E2AtanDown) = N3.frac (27106790259) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-27106790259) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (27106790259 : Int) * (157375507925052603499668474955136666207659186999317929759700831745624385840941506639474268654403153094728089563627627205058481 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (4265944885227993214607402726643284045571510521344970698054304716716489067986090755563684930442324427767061082437020925825362628296136579 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G018082E2AtanDown) * q11EdgeS002G018082E2AtanP6) = N3.frac (4265944885227993214607402726643284045571510521344970698054304716716489067986090755563684930442324427767061082437020925825362628296136579) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4265944885227993214607402726643284045571510521344970698054304716716489067986090755563684930442324427767061082437020925825362628296136579 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (4265944885227993214607402726643284045571510521344970698054304716716489067986090755563684930442324427767061082437020925825362628296136579 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G018082E2AtanDown) * q11EdgeS002G018082E2AtanP6) / (13 : Rat)) = N3.frac (4265944885227993214607402726643284045571510521344970698054304716716489067986090755563684930442324427767061082437020925825362628296136579) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-26295749579833374855601344459162140781961006002009294715049813540170734068104429196022334873549301391454836361295424767261640319167 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (4265944885227993214607402726643284045571510521344970698054304716716489067986090755563684930442324427767061082437020925825362628296136579 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-103316234492838587833357932474468792750206630604019611118009304170223130422697506160504885977116772184668052802516657994386766001288110642303375393292327939 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G018082E2AtanDown * q11EdgeS002G018082E2AtanH0) - (((-q11EdgeS002G018082E2AtanDown) * q11EdgeS002G018082E2AtanP6) / (13 : Rat))) = N3.frac (-103316234492838587833357932474468792750206630604019611118009304170223130422697506160504885977116772184668052802516657994386766001288110642303375393292327939) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-26295749579833374855601344459162140781961006002009294715049813540170734068104429196022334873549301391454836361295424767261640319167 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (4265944885227993214607402726643284045571510521344970698054304716716489067986090755563684930442324427767061082437020925825362628296136579 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-103316234492838584548580370848914017502506531088690896027946202734595692920882874288808303627826890400630656361926848613749732524781997756774151605267162109 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G018082E2AtanDown * q11EdgeS002G018082E2AtanH0) + (((-q11EdgeS002G018082E2AtanDown) * q11EdgeS002G018082E2AtanP6) / (13 : Rat))) = N3.frac (-103316234492838584548580370848914017502506531088690896027946202734595692920882874288808303627826890400630656361926848613749732524781997756774151605267162109) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-54213580517 : Int) * 549755813888 - (-27106790259 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS002G018082E2AtanUp - q11EdgeS002G018082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-103316234492838584548580370848914017502506531088690896027946202734595692920882874288808303627826890400630656361926848613749732524781997756774151605267162109 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-103316234490931315079057477646025236480153650551548350409777479515595438943475039138320885789850555922379584912261939703805562584890430725734742685838697469 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G018082E2AtanDown * q11EdgeS002G018082E2AtanH0) + (((-q11EdgeS002G018082E2AtanDown) * q11EdgeS002G018082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G018082E2AtanUp - q11EdgeS002G018082E2AtanDown)) = N3.frac (-103316234490931315079057477646025236480153650551548350409777479515595438943475039138320885789850555922379584912261939703805562584890430725734742685838697469) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G018082E2AtanSeries.lo = N3.frac (-103316234492838587833357932474468792750206630604019611118009304170223130422697506160504885977116772184668052802516657994386766001288110642303375393292327939) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f5fb7c9b5aceeb4f
  have hBridge53 : q11EdgeS002G018082E2AtanSeries.hi = N3.frac (-103316234490931315079057477646025236480153650551548350409777479515595438943475039138320885789850555922379584912261939703805562584890430725734742685838697469) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b0da33c8096b0eb1
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-103316234492838587833357932474468792750206630604019611118009304170223130422697506160504885977116772184668052802516657994386766001288110642303375393292327939 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-103316234492838587833357932474468792750206630604019611118009304170223130422697506160504885977116772184668052802516657994386766001288110642303375393292327939 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G018082E2AtanDown * q11EdgeS002G018082E2AtanH0) - (((-q11EdgeS002G018082E2AtanDown) * q11EdgeS002G018082E2AtanP6) / (13 : Rat))) = q11EdgeS002G018082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-103316234490931315079057477646025236480153650551548350409777479515595438943475039138320885789850555922379584912261939703805562584890430725734742685838697469 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-103316234490931315079057477646025236480153650551548350409777479515595438943475039138320885789850555922379584912261939703805562584890430725734742685838697469 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G018082E2AtanDown * q11EdgeS002G018082E2AtanH0) + (((-q11EdgeS002G018082E2AtanDown) * q11EdgeS002G018082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G018082E2AtanUp - q11EdgeS002G018082E2AtanDown)) = q11EdgeS002G018082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_55a50e01f9a3fc78 : q11EdgeS002G018082E2AtanShifted.lo = N3.frac (82872669190085319796274597954922037916057732542965379448727189050813587628800345756380158311061193294342965892741546900838882105719161905224813496323860818930040580448621) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G018082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eea99cadbba494ef : q11EdgeS002G018082E2AtanShifted.hi = N3.frac (16574533838053442300098072968278683641363902272979193707225675660638118841562777639821279833877333167404529267915267722335027005969675429149439201696397272279921468825527) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G018082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082E2AtanShifted_exact : atanS q11EdgeS002G018082E2AtanReduced = q11EdgeS002G018082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G018082E2AtanReduced q11EdgeS002G018082E2AtanRatio q11EdgeS002G018082E2AtanIndex q11EdgeS002G018082E2AtanSeries q11EdgeS002G018082E2AtanShifted
    q11EdgeS002G018082E2AtanIndex_exact q11EdgeS002G018082E2AtanRatio_exact q11EdgeS002G018082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G018082E2AtanSeries.lo = N3.frac (-103316234492838587833357932474468792750206630604019611118009304170223130422697506160504885977116772184668052802516657994386766001288110642303375393292327939) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f5fb7c9b5aceeb4f
  have hBridge9 : q11EdgeS002G018082E2AtanSeries.hi = N3.frac (-103316234490931315079057477646025236480153650551548350409777479515595438943475039138320885789850555922379584912261939703805562584890430725734742685838697469) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b0da33c8096b0eb1
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-103316234492838587833357932474468792750206630604019611118009304170223130422697506160504885977116772184668052802516657994386766001288110642303375393292327939 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (82872669190085319796274597954922037916057732542965379448727189050813587628800345756380158311061193294342965892741546900838882105719161905224813496323860818930040580448621 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS002G018082E2AtanSeries.lo) = N3.frac (82872669190085319796274597954922037916057732542965379448727189050813587628800345756380158311061193294342965892741546900838882105719161905224813496323860818930040580448621) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-103316234490931315079057477646025236480153650551548350409777479515595438943475039138320885789850555922379584912261939703805562584890430725734742685838697469 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (16574533838053442300098072968278683641363902272979193707225675660638118841562777639821279833877333167404529267915267722335027005969675429149439201696397272279921468825527 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS002G018082E2AtanSeries.hi) = N3.frac (16574533838053442300098072968278683641363902272979193707225675660638118841562777639821279833877333167404529267915267722335027005969675429149439201696397272279921468825527) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G018082E2AtanShifted.lo = N3.frac (82872669190085319796274597954922037916057732542965379448727189050813587628800345756380158311061193294342965892741546900838882105719161905224813496323860818930040580448621) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_55a50e01f9a3fc78
  have hBridge21 : q11EdgeS002G018082E2AtanShifted.hi = N3.frac (16574533838053442300098072968278683641363902272979193707225675660638118841562777639821279833877333167404529267915267722335027005969675429149439201696397272279921468825527) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eea99cadbba494ef
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (82872669190085319796274597954922037916057732542965379448727189050813587628800345756380158311061193294342965892741546900838882105719161905224813496323860818930040580448621 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (82872669190085319796274597954922037916057732542965379448727189050813587628800345756380158311061193294342965892741546900838882105719161905224813496323860818930040580448621 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS002G018082E2AtanSeries.lo) = q11EdgeS002G018082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (16574533838053442300098072968278683641363902272979193707225675660638118841562777639821279833877333167404529267915267722335027005969675429149439201696397272279921468825527 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (16574533838053442300098072968278683641363902272979193707225675660638118841562777639821279833877333167404529267915267722335027005969675429149439201696397272279921468825527 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS002G018082E2AtanSeries.hi) = q11EdgeS002G018082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G018082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_118fa6cb1e0e4110 : q11EdgeS002G018082E2AtanPositive.lo = N3.frac (46254711437718305014281724741859658526955956705785798040516789418226402518530271548027586126680086948390492503997311201303832627981420749797782401978230939914861842079817) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G018082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e8282290bd1a5486 : q11EdgeS002G018082E2AtanPositive.hi = N3.frac (231273557188773416776624349091406891557097715575506926321042527300567462730708105340171370567104654608069079417754645465557331826613127958957164417618869865593186843254419) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G018082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G018082E2AtanPositive_exact : atanP q11EdgeS002G018082E2AtanMagnitude = q11EdgeS002G018082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G018082E2AtanMagnitude q11EdgeS002G018082E2AtanReduced q11EdgeS002G018082E2AtanShifted q11EdgeS002G018082E2AtanPositive
    q11EdgeS002G018082E2AtanReduced_exact q11EdgeS002G018082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082E2AtanMagnitude = N3.frac (30787555005796186321) (13541882081250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13541882081250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13541882081249999999 rfl
  have hInt7 : (1 : Int) * 13541882081250000000 < (30787555005796186321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17245672924546186320 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G018082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G018082E2AtanShifted.lo = N3.frac (82872669190085319796274597954922037916057732542965379448727189050813587628800345756380158311061193294342965892741546900838882105719161905224813496323860818930040580448621) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_55a50e01f9a3fc78
  have hBridge24 : q11EdgeS002G018082E2AtanShifted.hi = N3.frac (16574533838053442300098072968278683641363902272979193707225675660638118841562777639821279833877333167404529267915267722335027005969675429149439201696397272279921468825527) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eea99cadbba494ef
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) - (16574533838053442300098072968278683641363902272979193707225675660638118841562777639821279833877333167404529267915267722335027005969675429149439201696397272279921468825527 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (46254711437718305014281724741859658526955956705785798040516789418226402518530271548027586126680086948390492503997311201303832627981420749797782401978230939914861842079817 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G018082E2AtanShifted.hi) = N3.frac (46254711437718305014281724741859658526955956705785798040516789418226402518530271548027586126680086948390492503997311201303832627981420749797782401978230939914861842079817) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (82872669190085319796274597954922037916057732542965379448727189050813587628800345756380158311061193294342965892741546900838882105719161905224813496323860818930040580448621 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (231273557188773416776624349091406891557097715575506926321042527300567462730708105340171370567104654608069079417754645465557331826613127958957164417618869865593186843254419 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G018082E2AtanShifted.lo) = N3.frac (231273557188773416776624349091406891557097715575506926321042527300567462730708105340171370567104654608069079417754645465557331826613127958957164417618869865593186843254419) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G018082E2AtanPositive.lo = N3.frac (46254711437718305014281724741859658526955956705785798040516789418226402518530271548027586126680086948390492503997311201303832627981420749797782401978230939914861842079817) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_118fa6cb1e0e4110
  have hBridge46 : q11EdgeS002G018082E2AtanPositive.hi = N3.frac (231273557188773416776624349091406891557097715575506926321042527300567462730708105340171370567104654608069079417754645465557331826613127958957164417618869865593186843254419) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e8282290bd1a5486
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (46254711437718305014281724741859658526955956705785798040516789418226402518530271548027586126680086948390492503997311201303832627981420749797782401978230939914861842079817 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (46254711437718305014281724741859658526955956705785798040516789418226402518530271548027586126680086948390492503997311201303832627981420749797782401978230939914861842079817 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G018082E2AtanShifted.hi) = q11EdgeS002G018082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (231273557188773416776624349091406891557097715575506926321042527300567462730708105340171370567104654608069079417754645465557331826613127958957164417618869865593186843254419 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (231273557188773416776624349091406891557097715575506926321042527300567462730708105340171370567104654608069079417754645465557331826613127958957164417618869865593186843254419 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G018082E2AtanShifted.lo) = q11EdgeS002G018082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G018082E2AtanValue_exact : atanI q11EdgeS002G018082E2AtanArgument = q11EdgeS002G018082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G018082E2AtanArgument q11EdgeS002G018082E2AtanMagnitude q11EdgeS002G018082E2AtanPositive q11EdgeS002G018082E2AtanValue
    q11EdgeS002G018082E2AtanMagnitude_exact q11EdgeS002G018082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082E2AtanArgument = N3.frac (30787555005796186321) (13541882081250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13541882081250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13541882081249999999 rfl
  have hInt7 : (0 : Int) * 13541882081250000000 ≤ (30787555005796186321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30787555005796186321 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G018082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G018082E2AtanPositive.lo = N3.frac (46254711437718305014281724741859658526955956705785798040516789418226402518530271548027586126680086948390492503997311201303832627981420749797782401978230939914861842079817) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_118fa6cb1e0e4110
  have hBridge10 : q11EdgeS002G018082E2AtanPositive.hi = N3.frac (231273557188773416776624349091406891557097715575506926321042527300567462730708105340171370567104654608069079417754645465557331826613127958957164417618869865593186843254419) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e8282290bd1a5486
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1271492599119 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (46254711437718305014281724741859658526955956705785798040516789418226402518530271548027586126680086948390492503997311201303832627981420749797782401978230939914861842079817 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 39125191629134290200151804035660618031232733807419842256491576718723528455315700937650656903487645397139848317576198431527238378260275221487883756152994839329442986196992 rfl
  have hInt13 : (46254711437718305014281724741859658526955956705785798040516789418226402518530271548027586126680086948390492503997311201303832627981420749797782401978230939914861842079817 : Int) * 1099511627776 < ((1271492599119 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 873148196354455062094324950233263211062904474917900105236629573564434559834191999826801133844264530936782185496160346307557444523309720484551010899805160670557013803007 rfl
  have hBridge14 : (rdn q11EdgeS002G018082E2AtanPositive.lo) = N3.frac (1271492599119) 1099511627776 := root129_rdn_cert (1271492599119 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1271492599121 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (231273557188773416776624349091406891557097715575506926321042527300567462730708105340171370567104654608069079417754645465557331826613127958957164417618869865593186843254419 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 195626303898922288804353563533342523471747069678347185584047627426236306373977973540714304644856910452495511529163326302675063464841061500308588524199201841973199995142143 rfl
  have hInt17 : (231273557188773416776624349091406891557097715575506926321042527300567462730708105340171370567104654608069079417754645465557331826613127958957164417618869865593186843254419 : Int) * 1099511627776 ≤ (1271492599121 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4365395228521437506877081396126882739731121733341526224593404035203508701771491146672985541802639187887640986198467586498915649076863209553585311064798158026800004857856 rfl
  have hBridge18 : (rup q11EdgeS002G018082E2AtanPositive.hi) = N3.frac (1271492599121) 1099511627776 := root129_rup_cert (1271492599121 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G018082E2AtanValue.lo = N3.frac (1271492599119) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G018082E2AtanValue.hi = N3.frac (1271492599121) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1271492599119 : Int) * 1099511627776 = (1271492599119 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G018082E2AtanPositive.lo) = q11EdgeS002G018082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1271492599121 : Int) * 1099511627776 = (1271492599121 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G018082E2AtanPositive.hi) = q11EdgeS002G018082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G018082E2 : EV := ⟨⟨((-72154665311 : Rat) / 137438953472), ((-288618661231 : Rat) / 549755813888)⟩, ⟨((-1865829847057 : Rat) / 2199023255552), ((-932914923465 : Rat) / 1099511627776)⟩, ⟨((1271492599119 : Rat) / 1099511627776), ((1271492599121 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G018082E2AtU_exact : edge q11EdgeS002G018082E2U q11EdgeS002G018082Y = q11EdgeS002G018082E2 := by
  refine q11Edge082_exact q11EdgeS002G018082E2U q11EdgeS002G018082Y q11EdgeS002G018082E2LogArgument q11EdgeS002G018082E2AtanArgument q11EdgeS002G018082E2LogValue q11EdgeS002G018082E2AtanValue q11EdgeS002G018082E2
    q11EdgeS002G018082E2LogArgument_exact q11EdgeS002G018082E2AtanArgument_exact q11EdgeS002G018082E2LogValue_exact q11EdgeS002G018082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G018082E2U = N3.frac (30787555005796186321) (78572607196634645000) := rfl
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
  have hInt18 : (0 : Int) * 78572607196634645000 ≤ (30787555005796186321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30787555005796186321 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G018082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15714521439326929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15714521439326928 rfl
  have hInt22 : (0 : Int) * 15714521439326929 ≤ (2708376416250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2708376416250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G018082E2LogValue.lo = N3.frac (-1865829847057) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G018082E2LogValue.hi = N3.frac (-932914923465) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1865829847057 : Int) * (2199023255552 : Int) = (-1865829847057 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082E2LogValue.lo) = N3.frac (-1865829847057) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-932914923465 : Int) * (1099511627776 : Int) = (-932914923465 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082E2LogValue.hi) = N3.frac (-932914923465) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G018082E2AtanValue.lo = N3.frac (1271492599119) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G018082E2AtanValue.hi = N3.frac (1271492599121) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1865829847057 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4064853102609 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4064853102609) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172782990474752021266211799040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (30787555005796186321 : Int) * (-4064853102609 : Int) * (172782990474752021266211799040000 : Int) = (-125146888487055876945216695211489 : Int) * 78572607196634645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G018082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082E2LogValue.lo) - (1 : Rat))) = N3.frac (-125146888487055876945216695211489) (172782990474752021266211799040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1079893690467200132913823744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2708376416250000 : Int) * (1271492599119 : Int) * (1079893690467200132913823744 : Int) = (215230035555644695455234375 : Int) * 15714521439326929 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G018082Y * q11EdgeS002G018082E2AtanValue.lo) = N3.frac (215230035555644695455234375) (1079893690467200132913823744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172782990474752021266211799040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1079893690467200132913823744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172782990474752021266211799040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-125146888487055876945216695211489 : Int) * 1079893690467200132913823744 + (215230035555644695455234375 : Int) * 172782990474752021266211799040000) * (172782990474752021266211799040000 : Int) = (-90710082798152725672379195211489 : Int) * 172782990474752021266211799040000 * 1079893690467200132913823744 := rfl
  have hBridge57 : ((q11EdgeS002G018082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082E2AtanValue.lo)) = N3.frac (-90710082798152725672379195211489) (172782990474752021266211799040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-932914923465 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2032426551241 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082E2LogValue.hi) - (1 : Rat)) = N3.frac (-2032426551241) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78572607196634645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (86391495237376010633105899520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (30787555005796186321 : Int) * (-2032426551241 : Int) * (86391495237376010633105899520000 : Int) = (-62573444241572928729740289774361 : Int) * 78572607196634645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G018082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082E2LogValue.hi) - (1 : Rat))) = N3.frac (-62573444241572928729740289774361) (86391495237376010633105899520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15714521439326929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1079893690467200132913823744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2708376416250000 : Int) * (1271492599121 : Int) * (1079893690467200132913823744 : Int) = (215230035555983242507265625 : Int) * 15714521439326929 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G018082Y * q11EdgeS002G018082E2AtanValue.hi) = N3.frac (215230035555983242507265625) (1079893690467200132913823744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (86391495237376010633105899520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1079893690467200132913823744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (86391495237376010633105899520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-62573444241572928729740289774361 : Int) * 1079893690467200132913823744 + (215230035555983242507265625 : Int) * 86391495237376010633105899520000) * (86391495237376010633105899520000 : Int) = (-45355041397094269329159039774361 : Int) * 86391495237376010633105899520000 * 1079893690467200132913823744 := rfl
  have hBridge77 : ((q11EdgeS002G018082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082E2AtanValue.hi)) = N3.frac (-45355041397094269329159039774361) (86391495237376010633105899520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172782990474752021266211799040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-577237322488 : Int) * 172782990474752021266211799040000 ≤ (-90710082798152725672379195211489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22824471585301330861993844801536 rfl
  have hInt80 : (-90710082798152725672379195211489 : Int) * 1099511627776 < ((-577237322488 : Int)+1) * 172782990474752021266211799040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 149958518889450690404217954238463 rfl
  have hBridge81 : (rdn ((q11EdgeS002G018082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082E2AtanValue.lo))) = N3.frac (-577237322488) 1099511627776 := root129_rdn_cert (-577237322488 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (86391495237376010633105899520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-577237322462 : Int)-1) * 86391495237376010633105899520000 < (-45355041397094269329159039774361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30959713177659540961126057508863 rfl
  have hInt84 : (-45355041397094269329159039774361 : Int) * 1099511627776 ≤ (-577237322462 : Int) * 86391495237376010633105899520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55431782059716469671979842011136 rfl
  have hBridge85 : (rup ((q11EdgeS002G018082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082E2AtanValue.hi))) = N3.frac (-577237322462) 1099511627776 := root129_rup_cert (-577237322462 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G018082E2.g.lo = N3.frac (-72154665311) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-577237322488 : Int) * 137438953472 = (-72154665311 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G018082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082E2AtanValue.lo))) = q11EdgeS002G018082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G018082E2.g.hi = N3.frac (-288618661231) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-577237322462 : Int) * 549755813888 = (-288618661231 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G018082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G018082Y * q11EdgeS002G018082E2AtanValue.hi))) = q11EdgeS002G018082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G018082E2.l.lo = N3.frac (-1865829847057) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1865829847057 : Int) * 2199023255552 = (-1865829847057 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082E2LogValue.lo) = q11EdgeS002G018082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G018082E2.l.hi = N3.frac (-932914923465) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-932914923465 : Int) * 1099511627776 = (-932914923465 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G018082E2LogValue.hi) = q11EdgeS002G018082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G018082E2.a.lo = N3.frac (1271492599119) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1271492599119 : Int) * 1099511627776 = (1271492599119 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G018082E2AtanValue.lo = q11EdgeS002G018082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G018082E2.a.hi = N3.frac (1271492599121) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1271492599121 : Int) * 1099511627776 = (1271492599121 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G018082E2AtanValue.hi = q11EdgeS002G018082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G018082E2_exact : edge (q11EdgeS002G018082X - 2) q11EdgeS002G018082Y = q11EdgeS002G018082E2 := by
  rw [q11EdgeS002G018082E2U_exact]
  exact q11EdgeS002G018082E2AtU_exact

end Li2Lean.P0.Q11Data
end
