/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G018.Coordinates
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
def q11EdgeS004G018082P06U : Rat := ((1555593912926980750929 : Rat) / 1425974688813266605000)
def q11EdgeS004G018082P06LogArgument : Rat := ((3573408503942539224332599801088892734363041 : Rat) / 2033403813136092531312791050808226025000000)
def q11EdgeS004G018082P06AtanArgument : Rat := ((1555593912926980750929 : Rat) / 1074027970775000000000)
theorem q11EdgeS004G018082P06U_exact : q11EdgeS004G018082X - pinnedEdge 6 = q11EdgeS004G018082P06U := by
  have hBridge1 : q11EdgeS004G018082X = N3.frac (2981568601740247355929) (1425974688813266605000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2981568601740247355929 : Int) * 32 - (32 : Int) * 1425974688813266605000) * (1425974688813266605000 : Int) = (1555593912926980750929 : Int) * 1425974688813266605000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G018082X - pinnedEdge 6) = N3.frac (1555593912926980750929) (1425974688813266605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G018082P06U = N3.frac (1555593912926980750929) (1425974688813266605000) := rfl
  have hInt9 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1555593912926980750929 : Int) * 1425974688813266605000 = (1555593912926980750929 : Int) * 1425974688813266605000 := rfl
  have hBridge12 : (q11EdgeS004G018082X - pinnedEdge 6) = q11EdgeS004G018082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G018082P06LogArgument_exact : q11EdgeS004G018082P06U ^ 2 + q11EdgeS004G018082Y ^ 2 = q11EdgeS004G018082P06LogArgument := by
  have hBridge1 : q11EdgeS004G018082P06U = N3.frac (1555593912926980750929) (1425974688813266605000) := rfl
  have hInt2 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1555593912926980750929 : Int) * (1555593912926980750929 : Int) * (2033403813136092531312791050808226025000000 : Int) = (2419872421935474970231974801088892734363041 : Int) * 1425974688813266605000 * 1425974688813266605000 := rfl
  have hBridge6 : (q11EdgeS004G018082P06U * q11EdgeS004G018082P06U) = N3.frac (2419872421935474970231974801088892734363041) (2033403813136092531312791050808226025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P06U ^ 2) = (q11EdgeS004G018082P06U * q11EdgeS004G018082P06U) := pow_two q11EdgeS004G018082P06U
  have hBridge8 : (q11EdgeS004G018082P06U ^ 2) = N3.frac (2419872421935474970231974801088892734363041) (2033403813136092531312791050808226025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082Y = N3.frac (214805594155000000) (285194937762653321) := rfl
  have hInt10 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (81336152525443701252511642032329041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (214805594155000000 : Int) * (214805594155000000 : Int) * (81336152525443701252511642032329041 : Int) = (46141443280282570164025000000000000 : Int) * 285194937762653321 * 285194937762653321 := rfl
  have hBridge14 : (q11EdgeS004G018082Y * q11EdgeS004G018082Y) = N3.frac (46141443280282570164025000000000000) (81336152525443701252511642032329041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G018082Y ^ 2) = (q11EdgeS004G018082Y * q11EdgeS004G018082Y) := pow_two q11EdgeS004G018082Y
  have hBridge16 : (q11EdgeS004G018082Y ^ 2) = N3.frac (46141443280282570164025000000000000) (81336152525443701252511642032329041) := hBridge15.trans hBridge14
  have hInt17 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (81336152525443701252511642032329041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((2419872421935474970231974801088892734363041 : Int) * 81336152525443701252511642032329041 + (46141443280282570164025000000000000 : Int) * 2033403813136092531312791050808226025000000) * (2033403813136092531312791050808226025000000 : Int) = (3573408503942539224332599801088892734363041 : Int) * 2033403813136092531312791050808226025000000 * 81336152525443701252511642032329041 := rfl
  have hBridge21 : ((q11EdgeS004G018082P06U ^ 2) + (q11EdgeS004G018082Y ^ 2)) = N3.frac (3573408503942539224332599801088892734363041) (2033403813136092531312791050808226025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G018082P06LogArgument = N3.frac (3573408503942539224332599801088892734363041) (2033403813136092531312791050808226025000000) := rfl
  have hInt23 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3573408503942539224332599801088892734363041 : Int) * 2033403813136092531312791050808226025000000 = (3573408503942539224332599801088892734363041 : Int) * 2033403813136092531312791050808226025000000 := rfl
  have hBridge26 : ((q11EdgeS004G018082P06U ^ 2) + (q11EdgeS004G018082Y ^ 2)) = q11EdgeS004G018082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G018082P06AtanArgument_exact : q11EdgeS004G018082P06U / q11EdgeS004G018082Y = q11EdgeS004G018082P06AtanArgument := by
  have hBridge1 : q11EdgeS004G018082P06U = N3.frac (1555593912926980750929) (1425974688813266605000) := rfl
  have hBridge2 : q11EdgeS004G018082Y = N3.frac (214805594155000000) (285194937762653321) := rfl
  have hInt3 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214805594155000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1555593912926980750929 : Int) * 285194937762653321 * (1074027970775000000000 : Int) = (1555593912926980750929 : Int) * 1425974688813266605000 * (214805594155000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G018082P06U / q11EdgeS004G018082Y) = N3.frac (1555593912926980750929) (1074027970775000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G018082P06AtanArgument = N3.frac (1555593912926980750929) (1074027970775000000000) := rfl
  have hInt10 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1555593912926980750929 : Int) * 1074027970775000000000 = (1555593912926980750929 : Int) * 1074027970775000000000 := rfl
  have hBridge13 : (q11EdgeS004G018082P06U / q11EdgeS004G018082Y) = q11EdgeS004G018082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G018082P06LogK : Int := 1
def q11EdgeS004G018082P06LogDown : Rat := ((483057543157 : Rat) / 549755813888)
def q11EdgeS004G018082P06LogUp : Rat := ((966115086315 : Rat) / 1099511627776)
def q11EdgeS004G018082P06LogY : Rat := ((-66698270731 : Rat) / 1032813357045)
theorem q11EdgeS004G018082P06LogK_exact : logRed q11EdgeS004G018082P06LogArgument = q11EdgeS004G018082P06LogK := by
  have hBridge1 : q11EdgeS004G018082P06LogArgument = N3.frac (3573408503942539224332599801088892734363041) (2033403813136092531312791050808226025000000) := rfl
  have hInt2 : (2033403813136092531312791050808226025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-368246367544498299799586216200767904625439 : Int) * 3573408503942539224332599801088892734363041 + (647138897266044091145642641713941448695974 : Int) * 2033403813136092531312791050808226025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G018082P06LogArgument.num = (3573408503942539224332599801088892734363041 : Int) ∧ q11EdgeS004G018082P06LogArgument.den = (2033403813136092531312791050808226025000000 : Nat) := N3.canonical hInt2 (-368246367544498299799586216200767904625439) (647138897266044091145642641713941448695974) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3573408503942539224332599801088892734363041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3573408503942539224332599801088892734363041 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3573408503942539224332599801088892734363041 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 2033403813136092531312791050808226025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2033403813136092531312791050808226025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2033403813136092531312791050808226025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4066807626272185062625582101616452050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3573408503942539224332599801088892734363041 : Int) * 1 * (4066807626272185062625582101616452050000000 : Int) = (3573408503942539224332599801088892734363041 : Int) * 2033403813136092531312791050808226025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G018082P06LogArgument / pow2z (1 : Int)) = N3.frac (3573408503942539224332599801088892734363041) (4066807626272185062625582101616452050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (4066807626272185062625582101616452050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4066807626272185062625582101616452049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3573408503942539224332599801088892734363041 : Int) * 3 ≤ (4 : Int) * 4066807626272185062625582101616452050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5547004993261122577504529003199129996910877 rfl
  have hBridge42 : (q11EdgeS004G018082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (4066807626272185062625582101616452050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4066807626272185062625582101616452049999999 rfl
  have hInt45 : (2 : Int) * 4066807626272185062625582101616452050000000 ≤ (3573408503942539224332599801088892734363041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2586610259283247547746635200033774103089123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G018082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G018082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G018082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3573408503942539224332599801088892734363041 : Int) - (Nat.log2 2033403813136092531312791050808226025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G018082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G018082P06LogDown_exact : rdn (q11EdgeS004G018082P06LogArgument / pow2z q11EdgeS004G018082P06LogK) = q11EdgeS004G018082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G018082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G018082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G018082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P06LogArgument = N3.frac (3573408503942539224332599801088892734363041) (2033403813136092531312791050808226025000000) := rfl
  have hInt10 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4066807626272185062625582101616452050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3573408503942539224332599801088892734363041 : Int) * 1 * (4066807626272185062625582101616452050000000 : Int) = (3573408503942539224332599801088892734363041 : Int) * 2033403813136092531312791050808226025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P06LogArgument / pow2z q11EdgeS004G018082P06LogK) = N3.frac (3573408503942539224332599801088892734363041) (4066807626272185062625582101616452050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4066807626272185062625582101616452050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (966115086314 : Int) * 4066807626272185062625582101616452050000000 ≤ (3573408503942539224332599801088892734363041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76690280769486949550176424774536743426816 rfl
  have hInt18 : (3573408503942539224332599801088892734363041 : Int) * 1099511627776 < ((966115086314 : Int)+1) * 4066807626272185062625582101616452050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3990117345502698113075405676841915306573183 rfl
  have hBridge19 : (rdn (q11EdgeS004G018082P06LogArgument / pow2z q11EdgeS004G018082P06LogK)) = N3.frac (966115086314) 1099511627776 := root129_rdn_cert (966115086314 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G018082P06LogDown = N3.frac (483057543157) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (966115086314 : Int) * 549755813888 = (483057543157 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G018082P06LogArgument / pow2z q11EdgeS004G018082P06LogK)) = q11EdgeS004G018082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G018082P06LogUp_exact : rup (q11EdgeS004G018082P06LogArgument / pow2z q11EdgeS004G018082P06LogK) = q11EdgeS004G018082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G018082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G018082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G018082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P06LogArgument = N3.frac (3573408503942539224332599801088892734363041) (2033403813136092531312791050808226025000000) := rfl
  have hInt10 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4066807626272185062625582101616452050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3573408503942539224332599801088892734363041 : Int) * 1 * (4066807626272185062625582101616452050000000 : Int) = (3573408503942539224332599801088892734363041 : Int) * 2033403813136092531312791050808226025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P06LogArgument / pow2z q11EdgeS004G018082P06LogK) = N3.frac (3573408503942539224332599801088892734363041) (4066807626272185062625582101616452050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4066807626272185062625582101616452050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((966115086315 : Int)-1) * 4066807626272185062625582101616452050000000 < (3573408503942539224332599801088892734363041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76690280769486949550176424774536743426815 rfl
  have hInt18 : (3573408503942539224332599801088892734363041 : Int) * 1099511627776 ≤ (966115086315 : Int) * 4066807626272185062625582101616452050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3990117345502698113075405676841915306573184 rfl
  have hBridge19 : (rup (q11EdgeS004G018082P06LogArgument / pow2z q11EdgeS004G018082P06LogK)) = N3.frac (966115086315) 1099511627776 := root129_rup_cert (966115086315 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G018082P06LogUp = N3.frac (966115086315) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (966115086315 : Int) * 1099511627776 = (966115086315 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G018082P06LogArgument / pow2z q11EdgeS004G018082P06LogK)) = q11EdgeS004G018082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G018082P06LogY_exact : logCoordinate q11EdgeS004G018082P06LogDown = q11EdgeS004G018082P06LogY := by
  have hBridge1 : q11EdgeS004G018082P06LogDown = N3.frac (483057543157) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((483057543157 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-66698270731 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G018082P06LogDown - (1 : Rat)) = N3.frac (-66698270731) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((483057543157 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1032813357045 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G018082P06LogDown + (1 : Rat)) = N3.frac (1032813357045) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1032813357045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1032813357045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-66698270731 : Int) * 549755813888 * (1032813357045 : Int) = (-66698270731 : Int) * 549755813888 * (1032813357045 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G018082P06LogDown - (1 : Rat)) / (q11EdgeS004G018082P06LogDown + (1 : Rat))) = N3.frac (-66698270731) (1032813357045) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G018082P06LogDown = ((q11EdgeS004G018082P06LogDown - (1 : Rat)) / (q11EdgeS004G018082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G018082P06LogDown = N3.frac (-66698270731) (1032813357045) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G018082P06LogY = N3.frac (-66698270731) (1032813357045) := rfl
  have hInt23 : (1032813357045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1032813357045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-66698270731 : Int) * 1032813357045 = (-66698270731 : Int) * 1032813357045 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G018082P06LogDown = q11EdgeS004G018082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G018082P06LogH0 : Rat := ((11832363592509958274987265106025307691743659903690877075631077382312085099955742427989098620935049033536326012547698675548 : Rat) / 11815896402859373434387593365094372660252179442898579877306144023124022371081808346481056879489308164888707881988798828125)
def q11EdgeS004G018082P06LogH1 : Rat := ((3701607264481625557538576614517443357692948069486943173220969302350243503370184962988784613125943 : Rat) / 11077021096131096718067319803523234772731708902100160281346133911074218079452053827241705864453125)
def q11EdgeS004G018082P06LogH2 : Rat := ((2083076819581210683567093251307976072074038486494227984381110708653169888 : Rat) / 10384349369755868096307432143393706968815963351715361790719912724087078125)
def q11EdgeS004G018082P06LogH3 : Rat := ((1395239595942327943649503956129662904842965434383 : Rat) / 9734992007085085128640394153782547434897389583125)
def q11EdgeS004G018082P06LogH4 : Rat := ((145355255176083223505204 : Rat) / 1303748637266243240272475)
def q11EdgeS004G018082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G018082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G018082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G018082P06LogP1 : Rat := ((4448659318505771274361 : Rat) / 1066703430490562651132025)
def q11EdgeS004G018082P06LogP2 : Rat := ((19790569732128233309181398873564749935958321 : Rat) / 1137856208620334625425500615377180869013980600625)
def q11EdgeS004G018082P06LogP3 : Rat := ((88041502457370530755516536016610732908940381466243011149951907881 : Rat) / 1213755121140296270996972588188874840510956755395302027486743045672515625)
def q11EdgeS004G018082P06LogP4 : Rat := ((391666650322230172318655624270762482286096438563701451308966643698909393670836649139041 : Rat) / 1294716751495842473540336080931287181228381559985733019897600067528155359935954343443835750390625)
def q11EdgeS004G018082P06LogP5 : Rat := ((1742391493703930699484311533686405553048576405242011682260264583948020511521136118871064302030153800047427801 : Rat) / 1381078800334212479344004419296744856393111882936197647996822028676833783632938637900383271628620434857121700492197265625)
def q11EdgeS004G018082P06LogP6 : Rat := ((7751306154951181205693543637061909323415796448521664792368109951677778111730054347857527945231573792240264415749714059151909910161 : Rat) / 1473201494094295275779241552477397877620708769782272505374226065495074306980819537549260603573750919345170507275510552013900381697433515869140625)
theorem q11EdgeS004G018082P06LogH6_exact : hsum (q11EdgeS004G018082P06LogY ^ 2) 6 0 = q11EdgeS004G018082P06LogH6 := by
  have hBridge1 : q11EdgeS004G018082P06LogY = N3.frac (-66698270731) (1032813357045) := rfl
  have hInt2 : (1032813357045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1032813357045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1066703430490562651132025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-66698270731 : Int) * (-66698270731 : Int) * (1066703430490562651132025 : Int) = (4448659318505771274361 : Int) * 1032813357045 * 1032813357045 := rfl
  have hBridge6 : (q11EdgeS004G018082P06LogY * q11EdgeS004G018082P06LogY) = N3.frac (4448659318505771274361) (1066703430490562651132025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P06LogY ^ 2) = (q11EdgeS004G018082P06LogY * q11EdgeS004G018082P06LogY) := pow_two q11EdgeS004G018082P06LogY
  have hBridge8 : (q11EdgeS004G018082P06LogY ^ 2) = N3.frac (4448659318505771274361) (1066703430490562651132025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G018082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G018082P06LogH5_exact : hsum (q11EdgeS004G018082P06LogY ^ 2) 5 1 = q11EdgeS004G018082P06LogH5 := by
  have hBridge1 : q11EdgeS004G018082P06LogY = N3.frac (-66698270731) (1032813357045) := rfl
  have hInt2 : (1032813357045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1032813357045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1066703430490562651132025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-66698270731 : Int) * (-66698270731 : Int) * (1066703430490562651132025 : Int) = (4448659318505771274361 : Int) * 1032813357045 * 1032813357045 := rfl
  have hBridge6 : (q11EdgeS004G018082P06LogY * q11EdgeS004G018082P06LogY) = N3.frac (4448659318505771274361) (1066703430490562651132025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P06LogY ^ 2) = (q11EdgeS004G018082P06LogY * q11EdgeS004G018082P06LogY) := pow_two q11EdgeS004G018082P06LogY
  have hBridge8 : (q11EdgeS004G018082P06LogY ^ 2) = N3.frac (4448659318505771274361) (1066703430490562651132025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1066703430490562651132025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4448659318505771274361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1066703430490562651132025 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G018082P06LogY ^ 2) * q11EdgeS004G018082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G018082P06LogY ^ 2) * q11EdgeS004G018082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G018082P06LogY ^ 2) * q11EdgeS004G018082P06LogH6)) = q11EdgeS004G018082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082P06LogY ^ 2) 5 0 q11EdgeS004G018082P06LogH6 q11EdgeS004G018082P06LogH5 q11EdgeS004G018082P06LogH6_exact hBridge32
theorem q11EdgeS004G018082P06LogH4_exact : hsum (q11EdgeS004G018082P06LogY ^ 2) 4 2 = q11EdgeS004G018082P06LogH4 := by
  have hBridge1 : q11EdgeS004G018082P06LogY = N3.frac (-66698270731) (1032813357045) := rfl
  have hInt2 : (1032813357045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1032813357045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1066703430490562651132025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-66698270731 : Int) * (-66698270731 : Int) * (1066703430490562651132025 : Int) = (4448659318505771274361 : Int) * 1032813357045 * 1032813357045 := rfl
  have hBridge6 : (q11EdgeS004G018082P06LogY * q11EdgeS004G018082P06LogY) = N3.frac (4448659318505771274361) (1066703430490562651132025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P06LogY ^ 2) = (q11EdgeS004G018082P06LogY * q11EdgeS004G018082P06LogY) := pow_two q11EdgeS004G018082P06LogY
  have hBridge8 : (q11EdgeS004G018082P06LogY ^ 2) = N3.frac (4448659318505771274361) (1066703430490562651132025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P06LogH4 = N3.frac (145355255176083223505204) (1303748637266243240272475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1066703430490562651132025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11733737735396189162452275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4448659318505771274361 : Int) * (1 : Int) * (11733737735396189162452275 : Int) = (4448659318505771274361 : Int) * 1066703430490562651132025 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G018082P06LogY ^ 2) * q11EdgeS004G018082P06LogH5) = N3.frac (4448659318505771274361) (11733737735396189162452275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11733737735396189162452275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1303748637266243240272475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11733737735396189162452275 + (4448659318505771274361 : Int) * 9) * (1303748637266243240272475 : Int) = (145355255176083223505204 : Int) * 9 * 11733737735396189162452275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G018082P06LogY ^ 2) * q11EdgeS004G018082P06LogH5)) = N3.frac (145355255176083223505204) (1303748637266243240272475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1303748637266243240272475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1303748637266243240272475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (145355255176083223505204 : Int) * 1303748637266243240272475 = (145355255176083223505204 : Int) * 1303748637266243240272475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G018082P06LogY ^ 2) * q11EdgeS004G018082P06LogH5)) = q11EdgeS004G018082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082P06LogY ^ 2) 4 1 q11EdgeS004G018082P06LogH5 q11EdgeS004G018082P06LogH4 q11EdgeS004G018082P06LogH5_exact hBridge32
theorem q11EdgeS004G018082P06LogH3_exact : hsum (q11EdgeS004G018082P06LogY ^ 2) 3 3 = q11EdgeS004G018082P06LogH3 := by
  have hBridge1 : q11EdgeS004G018082P06LogY = N3.frac (-66698270731) (1032813357045) := rfl
  have hInt2 : (1032813357045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1032813357045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1066703430490562651132025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-66698270731 : Int) * (-66698270731 : Int) * (1066703430490562651132025 : Int) = (4448659318505771274361 : Int) * 1032813357045 * 1032813357045 := rfl
  have hBridge6 : (q11EdgeS004G018082P06LogY * q11EdgeS004G018082P06LogY) = N3.frac (4448659318505771274361) (1066703430490562651132025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P06LogY ^ 2) = (q11EdgeS004G018082P06LogY * q11EdgeS004G018082P06LogY) := pow_two q11EdgeS004G018082P06LogY
  have hBridge8 : (q11EdgeS004G018082P06LogY ^ 2) = N3.frac (4448659318505771274361) (1066703430490562651132025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P06LogH3 = N3.frac (1395239595942327943649503956129662904842965434383) (9734992007085085128640394153782547434897389583125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082P06LogH4 = N3.frac (145355255176083223505204) (1303748637266243240272475) := rfl
  have hInt19 : (1066703430490562651132025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1303748637266243240272475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1390713143869297875520056307683221062128198511875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4448659318505771274361 : Int) * (145355255176083223505204 : Int) * (1390713143869297875520056307683221062128198511875 : Int) = (646636010432866875635378349491691816395274644 : Int) * 1066703430490562651132025 * 1303748637266243240272475 := rfl
  have hBridge23 : ((q11EdgeS004G018082P06LogY ^ 2) * q11EdgeS004G018082P06LogH4) = N3.frac (646636010432866875635378349491691816395274644) (1390713143869297875520056307683221062128198511875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1390713143869297875520056307683221062128198511875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9734992007085085128640394153782547434897389583125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1390713143869297875520056307683221062128198511875 + (646636010432866875635378349491691816395274644 : Int) * 7) * (9734992007085085128640394153782547434897389583125 : Int) = (1395239595942327943649503956129662904842965434383 : Int) * 7 * 1390713143869297875520056307683221062128198511875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G018082P06LogY ^ 2) * q11EdgeS004G018082P06LogH4)) = N3.frac (1395239595942327943649503956129662904842965434383) (9734992007085085128640394153782547434897389583125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9734992007085085128640394153782547434897389583125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9734992007085085128640394153782547434897389583125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1395239595942327943649503956129662904842965434383 : Int) * 9734992007085085128640394153782547434897389583125 = (1395239595942327943649503956129662904842965434383 : Int) * 9734992007085085128640394153782547434897389583125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G018082P06LogY ^ 2) * q11EdgeS004G018082P06LogH4)) = q11EdgeS004G018082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082P06LogY ^ 2) 3 2 q11EdgeS004G018082P06LogH4 q11EdgeS004G018082P06LogH3 q11EdgeS004G018082P06LogH4_exact hBridge32
theorem q11EdgeS004G018082P06LogH2_exact : hsum (q11EdgeS004G018082P06LogY ^ 2) 2 4 = q11EdgeS004G018082P06LogH2 := by
  have hBridge1 : q11EdgeS004G018082P06LogY = N3.frac (-66698270731) (1032813357045) := rfl
  have hInt2 : (1032813357045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1032813357045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1066703430490562651132025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-66698270731 : Int) * (-66698270731 : Int) * (1066703430490562651132025 : Int) = (4448659318505771274361 : Int) * 1032813357045 * 1032813357045 := rfl
  have hBridge6 : (q11EdgeS004G018082P06LogY * q11EdgeS004G018082P06LogY) = N3.frac (4448659318505771274361) (1066703430490562651132025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P06LogY ^ 2) = (q11EdgeS004G018082P06LogY * q11EdgeS004G018082P06LogY) := pow_two q11EdgeS004G018082P06LogY
  have hBridge8 : (q11EdgeS004G018082P06LogY ^ 2) = N3.frac (4448659318505771274361) (1066703430490562651132025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P06LogH2 = N3.frac (2083076819581210683567093251307976072074038486494227984381110708653169888) (10384349369755868096307432143393706968815963351715361790719912724087078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082P06LogH3 = N3.frac (1395239595942327943649503956129662904842965434383) (9734992007085085128640394153782547434897389583125) := rfl
  have hInt19 : (1066703430490562651132025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9734992007085085128640394153782547434897389583125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10384349369755868096307432143393706968815963351715361790719912724087078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4448659318505771274361 : Int) * (1395239595942327943649503956129662904842965434383 : Int) * (10384349369755868096307432143393706968815963351715361790719912724087078125 : Int) = (6206945630037064305606822629234678310845816151155626237128163835754263 : Int) * 1066703430490562651132025 * 9734992007085085128640394153782547434897389583125 := rfl
  have hBridge23 : ((q11EdgeS004G018082P06LogY ^ 2) * q11EdgeS004G018082P06LogH3) = N3.frac (6206945630037064305606822629234678310845816151155626237128163835754263) (10384349369755868096307432143393706968815963351715361790719912724087078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10384349369755868096307432143393706968815963351715361790719912724087078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10384349369755868096307432143393706968815963351715361790719912724087078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10384349369755868096307432143393706968815963351715361790719912724087078125 + (6206945630037064305606822629234678310845816151155626237128163835754263 : Int) * 5) * (10384349369755868096307432143393706968815963351715361790719912724087078125 : Int) = (2083076819581210683567093251307976072074038486494227984381110708653169888 : Int) * 5 * 10384349369755868096307432143393706968815963351715361790719912724087078125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G018082P06LogY ^ 2) * q11EdgeS004G018082P06LogH3)) = N3.frac (2083076819581210683567093251307976072074038486494227984381110708653169888) (10384349369755868096307432143393706968815963351715361790719912724087078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10384349369755868096307432143393706968815963351715361790719912724087078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10384349369755868096307432143393706968815963351715361790719912724087078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2083076819581210683567093251307976072074038486494227984381110708653169888 : Int) * 10384349369755868096307432143393706968815963351715361790719912724087078125 = (2083076819581210683567093251307976072074038486494227984381110708653169888 : Int) * 10384349369755868096307432143393706968815963351715361790719912724087078125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G018082P06LogY ^ 2) * q11EdgeS004G018082P06LogH3)) = q11EdgeS004G018082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082P06LogY ^ 2) 2 3 q11EdgeS004G018082P06LogH3 q11EdgeS004G018082P06LogH2 q11EdgeS004G018082P06LogH3_exact hBridge32
theorem q11EdgeS004G018082P06LogH1_exact : hsum (q11EdgeS004G018082P06LogY ^ 2) 1 5 = q11EdgeS004G018082P06LogH1 := by
  have hBridge1 : q11EdgeS004G018082P06LogY = N3.frac (-66698270731) (1032813357045) := rfl
  have hInt2 : (1032813357045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1032813357045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1066703430490562651132025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-66698270731 : Int) * (-66698270731 : Int) * (1066703430490562651132025 : Int) = (4448659318505771274361 : Int) * 1032813357045 * 1032813357045 := rfl
  have hBridge6 : (q11EdgeS004G018082P06LogY * q11EdgeS004G018082P06LogY) = N3.frac (4448659318505771274361) (1066703430490562651132025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P06LogY ^ 2) = (q11EdgeS004G018082P06LogY * q11EdgeS004G018082P06LogY) := pow_two q11EdgeS004G018082P06LogY
  have hBridge8 : (q11EdgeS004G018082P06LogY ^ 2) = N3.frac (4448659318505771274361) (1066703430490562651132025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P06LogH1 = N3.frac (3701607264481625557538576614517443357692948069486943173220969302350243503370184962988784613125943) (11077021096131096718067319803523234772731708902100160281346133911074218079452053827241705864453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082P06LogH2 = N3.frac (2083076819581210683567093251307976072074038486494227984381110708653169888) (10384349369755868096307432143393706968815963351715361790719912724087078125) := rfl
  have hInt19 : (1066703430490562651132025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10384349369755868096307432143393706968815963351715361790719912724087078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11077021096131096718067319803523234772731708902100160281346133911074218079452053827241705864453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4448659318505771274361 : Int) * (2083076819581210683567093251307976072074038486494227984381110708653169888 : Int) * (11077021096131096718067319803523234772731708902100160281346133911074218079452053827241705864453125 : Int) = (9266899104593318182803346676365100115711768786889746105591331992170810219500353908215991641568 : Int) * 1066703430490562651132025 * 10384349369755868096307432143393706968815963351715361790719912724087078125 := rfl
  have hBridge23 : ((q11EdgeS004G018082P06LogY ^ 2) * q11EdgeS004G018082P06LogH2) = N3.frac (9266899104593318182803346676365100115711768786889746105591331992170810219500353908215991641568) (11077021096131096718067319803523234772731708902100160281346133911074218079452053827241705864453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11077021096131096718067319803523234772731708902100160281346133911074218079452053827241705864453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11077021096131096718067319803523234772731708902100160281346133911074218079452053827241705864453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11077021096131096718067319803523234772731708902100160281346133911074218079452053827241705864453125 + (9266899104593318182803346676365100115711768786889746105591331992170810219500353908215991641568 : Int) * 3) * (11077021096131096718067319803523234772731708902100160281346133911074218079452053827241705864453125 : Int) = (3701607264481625557538576614517443357692948069486943173220969302350243503370184962988784613125943 : Int) * 3 * 11077021096131096718067319803523234772731708902100160281346133911074218079452053827241705864453125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G018082P06LogY ^ 2) * q11EdgeS004G018082P06LogH2)) = N3.frac (3701607264481625557538576614517443357692948069486943173220969302350243503370184962988784613125943) (11077021096131096718067319803523234772731708902100160281346133911074218079452053827241705864453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11077021096131096718067319803523234772731708902100160281346133911074218079452053827241705864453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11077021096131096718067319803523234772731708902100160281346133911074218079452053827241705864453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3701607264481625557538576614517443357692948069486943173220969302350243503370184962988784613125943 : Int) * 11077021096131096718067319803523234772731708902100160281346133911074218079452053827241705864453125 = (3701607264481625557538576614517443357692948069486943173220969302350243503370184962988784613125943 : Int) * 11077021096131096718067319803523234772731708902100160281346133911074218079452053827241705864453125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G018082P06LogY ^ 2) * q11EdgeS004G018082P06LogH2)) = q11EdgeS004G018082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082P06LogY ^ 2) 1 4 q11EdgeS004G018082P06LogH2 q11EdgeS004G018082P06LogH1 q11EdgeS004G018082P06LogH2_exact hBridge32
theorem q11EdgeS004G018082P06LogH0_exact : hsum (q11EdgeS004G018082P06LogY ^ 2) 0 6 = q11EdgeS004G018082P06LogH0 := by
  have hBridge1 : q11EdgeS004G018082P06LogY = N3.frac (-66698270731) (1032813357045) := rfl
  have hInt2 : (1032813357045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1032813357045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1066703430490562651132025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-66698270731 : Int) * (-66698270731 : Int) * (1066703430490562651132025 : Int) = (4448659318505771274361 : Int) * 1032813357045 * 1032813357045 := rfl
  have hBridge6 : (q11EdgeS004G018082P06LogY * q11EdgeS004G018082P06LogY) = N3.frac (4448659318505771274361) (1066703430490562651132025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P06LogY ^ 2) = (q11EdgeS004G018082P06LogY * q11EdgeS004G018082P06LogY) := pow_two q11EdgeS004G018082P06LogY
  have hBridge8 : (q11EdgeS004G018082P06LogY ^ 2) = N3.frac (4448659318505771274361) (1066703430490562651132025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P06LogH0 = N3.frac (11832363592509958274987265106025307691743659903690877075631077382312085099955742427989098620935049033536326012547698675548) (11815896402859373434387593365094372660252179442898579877306144023124022371081808346481056879489308164888707881988798828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082P06LogH1 = N3.frac (3701607264481625557538576614517443357692948069486943173220969302350243503370184962988784613125943) (11077021096131096718067319803523234772731708902100160281346133911074218079452053827241705864453125) := rfl
  have hInt19 : (1066703430490562651132025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11077021096131096718067319803523234772731708902100160281346133911074218079452053827241705864453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11815896402859373434387593365094372660252179442898579877306144023124022371081808346481056879489308164888707881988798828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4448659318505771274361 : Int) * (3701607264481625557538576614517443357692948069486943173220969302350243503370184962988784613125943 : Int) * (11815896402859373434387593365094372660252179442898579877306144023124022371081808346481056879489308164888707881988798828125 : Int) = (16467189650584840599671740930935031491480460792297198324933359188062728873934081508041741445740868647618130558899847423 : Int) * 1066703430490562651132025 * 11077021096131096718067319803523234772731708902100160281346133911074218079452053827241705864453125 := rfl
  have hBridge23 : ((q11EdgeS004G018082P06LogY ^ 2) * q11EdgeS004G018082P06LogH1) = N3.frac (16467189650584840599671740930935031491480460792297198324933359188062728873934081508041741445740868647618130558899847423) (11815896402859373434387593365094372660252179442898579877306144023124022371081808346481056879489308164888707881988798828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11815896402859373434387593365094372660252179442898579877306144023124022371081808346481056879489308164888707881988798828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11815896402859373434387593365094372660252179442898579877306144023124022371081808346481056879489308164888707881988798828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11815896402859373434387593365094372660252179442898579877306144023124022371081808346481056879489308164888707881988798828125 + (16467189650584840599671740930935031491480460792297198324933359188062728873934081508041741445740868647618130558899847423 : Int) * 1) * (11815896402859373434387593365094372660252179442898579877306144023124022371081808346481056879489308164888707881988798828125 : Int) = (11832363592509958274987265106025307691743659903690877075631077382312085099955742427989098620935049033536326012547698675548 : Int) * 1 * 11815896402859373434387593365094372660252179442898579877306144023124022371081808346481056879489308164888707881988798828125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G018082P06LogY ^ 2) * q11EdgeS004G018082P06LogH1)) = N3.frac (11832363592509958274987265106025307691743659903690877075631077382312085099955742427989098620935049033536326012547698675548) (11815896402859373434387593365094372660252179442898579877306144023124022371081808346481056879489308164888707881988798828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11815896402859373434387593365094372660252179442898579877306144023124022371081808346481056879489308164888707881988798828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11815896402859373434387593365094372660252179442898579877306144023124022371081808346481056879489308164888707881988798828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11832363592509958274987265106025307691743659903690877075631077382312085099955742427989098620935049033536326012547698675548 : Int) * 11815896402859373434387593365094372660252179442898579877306144023124022371081808346481056879489308164888707881988798828125 = (11832363592509958274987265106025307691743659903690877075631077382312085099955742427989098620935049033536326012547698675548 : Int) * 11815896402859373434387593365094372660252179442898579877306144023124022371081808346481056879489308164888707881988798828125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G018082P06LogY ^ 2) * q11EdgeS004G018082P06LogH1)) = q11EdgeS004G018082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082P06LogY ^ 2) 0 5 q11EdgeS004G018082P06LogH1 q11EdgeS004G018082P06LogH0 q11EdgeS004G018082P06LogH1_exact hBridge32
theorem q11EdgeS004G018082P06LogP0_exact : (q11EdgeS004G018082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G018082P06LogP0 := by
  have hBridge1 : q11EdgeS004G018082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G018082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G018082P06LogP1_exact : (q11EdgeS004G018082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G018082P06LogP1 := by
  have hBridge1 : q11EdgeS004G018082P06LogP1 = N3.frac (4448659318505771274361) (1066703430490562651132025) := rfl
  have hBridge2 : q11EdgeS004G018082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G018082P06LogY = N3.frac (-66698270731) (1032813357045) := rfl
  have hInt4 : (1032813357045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1032813357045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1066703430490562651132025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-66698270731 : Int) * (-66698270731 : Int) * (1066703430490562651132025 : Int) = (4448659318505771274361 : Int) * 1032813357045 * 1032813357045 := rfl
  have hBridge8 : (q11EdgeS004G018082P06LogY * q11EdgeS004G018082P06LogY) = N3.frac (4448659318505771274361) (1066703430490562651132025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P06LogY ^ 2) = (q11EdgeS004G018082P06LogY * q11EdgeS004G018082P06LogY) := pow_two q11EdgeS004G018082P06LogY
  have hBridge10 : (q11EdgeS004G018082P06LogY ^ 2) = N3.frac (4448659318505771274361) (1066703430490562651132025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1066703430490562651132025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1066703430490562651132025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4448659318505771274361 : Int) * (1066703430490562651132025 : Int) = (4448659318505771274361 : Int) * 1 * 1066703430490562651132025 := rfl
  have hBridge15 : (q11EdgeS004G018082P06LogP0 * (q11EdgeS004G018082P06LogY ^ 2)) = N3.frac (4448659318505771274361) (1066703430490562651132025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1066703430490562651132025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1066703430490562651132025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4448659318505771274361 : Int) * 1066703430490562651132025 = (4448659318505771274361 : Int) * 1066703430490562651132025 := rfl
  have hBridge19 : (q11EdgeS004G018082P06LogP0 * (q11EdgeS004G018082P06LogY ^ 2)) = q11EdgeS004G018082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P06LogY ^ 2) 0 q11EdgeS004G018082P06LogP0 q11EdgeS004G018082P06LogP1 q11EdgeS004G018082P06LogP0_exact hBridge19
theorem q11EdgeS004G018082P06LogP2_exact : (q11EdgeS004G018082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G018082P06LogP2 := by
  have hBridge1 : q11EdgeS004G018082P06LogP2 = N3.frac (19790569732128233309181398873564749935958321) (1137856208620334625425500615377180869013980600625) := rfl
  have hBridge2 : q11EdgeS004G018082P06LogP1 = N3.frac (4448659318505771274361) (1066703430490562651132025) := rfl
  have hBridge3 : q11EdgeS004G018082P06LogY = N3.frac (-66698270731) (1032813357045) := rfl
  have hInt4 : (1032813357045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1032813357045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1066703430490562651132025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-66698270731 : Int) * (-66698270731 : Int) * (1066703430490562651132025 : Int) = (4448659318505771274361 : Int) * 1032813357045 * 1032813357045 := rfl
  have hBridge8 : (q11EdgeS004G018082P06LogY * q11EdgeS004G018082P06LogY) = N3.frac (4448659318505771274361) (1066703430490562651132025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P06LogY ^ 2) = (q11EdgeS004G018082P06LogY * q11EdgeS004G018082P06LogY) := pow_two q11EdgeS004G018082P06LogY
  have hBridge10 : (q11EdgeS004G018082P06LogY ^ 2) = N3.frac (4448659318505771274361) (1066703430490562651132025) := hBridge9.trans hBridge8
  have hInt11 : (1066703430490562651132025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1066703430490562651132025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1137856208620334625425500615377180869013980600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4448659318505771274361 : Int) * (4448659318505771274361 : Int) * (1137856208620334625425500615377180869013980600625 : Int) = (19790569732128233309181398873564749935958321 : Int) * 1066703430490562651132025 * 1066703430490562651132025 := rfl
  have hBridge15 : (q11EdgeS004G018082P06LogP1 * (q11EdgeS004G018082P06LogY ^ 2)) = N3.frac (19790569732128233309181398873564749935958321) (1137856208620334625425500615377180869013980600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1137856208620334625425500615377180869013980600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1137856208620334625425500615377180869013980600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19790569732128233309181398873564749935958321 : Int) * 1137856208620334625425500615377180869013980600625 = (19790569732128233309181398873564749935958321 : Int) * 1137856208620334625425500615377180869013980600625 := rfl
  have hBridge19 : (q11EdgeS004G018082P06LogP1 * (q11EdgeS004G018082P06LogY ^ 2)) = q11EdgeS004G018082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P06LogY ^ 2) 1 q11EdgeS004G018082P06LogP1 q11EdgeS004G018082P06LogP2 q11EdgeS004G018082P06LogP1_exact hBridge19
theorem q11EdgeS004G018082P06LogP3_exact : (q11EdgeS004G018082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G018082P06LogP3 := by
  have hBridge1 : q11EdgeS004G018082P06LogP3 = N3.frac (88041502457370530755516536016610732908940381466243011149951907881) (1213755121140296270996972588188874840510956755395302027486743045672515625) := rfl
  have hBridge2 : q11EdgeS004G018082P06LogP2 = N3.frac (19790569732128233309181398873564749935958321) (1137856208620334625425500615377180869013980600625) := rfl
  have hBridge3 : q11EdgeS004G018082P06LogY = N3.frac (-66698270731) (1032813357045) := rfl
  have hInt4 : (1032813357045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1032813357045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1066703430490562651132025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-66698270731 : Int) * (-66698270731 : Int) * (1066703430490562651132025 : Int) = (4448659318505771274361 : Int) * 1032813357045 * 1032813357045 := rfl
  have hBridge8 : (q11EdgeS004G018082P06LogY * q11EdgeS004G018082P06LogY) = N3.frac (4448659318505771274361) (1066703430490562651132025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P06LogY ^ 2) = (q11EdgeS004G018082P06LogY * q11EdgeS004G018082P06LogY) := pow_two q11EdgeS004G018082P06LogY
  have hBridge10 : (q11EdgeS004G018082P06LogY ^ 2) = N3.frac (4448659318505771274361) (1066703430490562651132025) := hBridge9.trans hBridge8
  have hInt11 : (1137856208620334625425500615377180869013980600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1066703430490562651132025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1213755121140296270996972588188874840510956755395302027486743045672515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19790569732128233309181398873564749935958321 : Int) * (4448659318505771274361 : Int) * (1213755121140296270996972588188874840510956755395302027486743045672515625 : Int) = (88041502457370530755516536016610732908940381466243011149951907881 : Int) * 1137856208620334625425500615377180869013980600625 * 1066703430490562651132025 := rfl
  have hBridge15 : (q11EdgeS004G018082P06LogP2 * (q11EdgeS004G018082P06LogY ^ 2)) = N3.frac (88041502457370530755516536016610732908940381466243011149951907881) (1213755121140296270996972588188874840510956755395302027486743045672515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1213755121140296270996972588188874840510956755395302027486743045672515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1213755121140296270996972588188874840510956755395302027486743045672515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (88041502457370530755516536016610732908940381466243011149951907881 : Int) * 1213755121140296270996972588188874840510956755395302027486743045672515625 = (88041502457370530755516536016610732908940381466243011149951907881 : Int) * 1213755121140296270996972588188874840510956755395302027486743045672515625 := rfl
  have hBridge19 : (q11EdgeS004G018082P06LogP2 * (q11EdgeS004G018082P06LogY ^ 2)) = q11EdgeS004G018082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P06LogY ^ 2) 2 q11EdgeS004G018082P06LogP2 q11EdgeS004G018082P06LogP3 q11EdgeS004G018082P06LogP2_exact hBridge19
theorem q11EdgeS004G018082P06LogP4_exact : (q11EdgeS004G018082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G018082P06LogP4 := by
  have hBridge1 : q11EdgeS004G018082P06LogP4 = N3.frac (391666650322230172318655624270762482286096438563701451308966643698909393670836649139041) (1294716751495842473540336080931287181228381559985733019897600067528155359935954343443835750390625) := rfl
  have hBridge2 : q11EdgeS004G018082P06LogP3 = N3.frac (88041502457370530755516536016610732908940381466243011149951907881) (1213755121140296270996972588188874840510956755395302027486743045672515625) := rfl
  have hBridge3 : q11EdgeS004G018082P06LogY = N3.frac (-66698270731) (1032813357045) := rfl
  have hInt4 : (1032813357045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1032813357045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1066703430490562651132025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-66698270731 : Int) * (-66698270731 : Int) * (1066703430490562651132025 : Int) = (4448659318505771274361 : Int) * 1032813357045 * 1032813357045 := rfl
  have hBridge8 : (q11EdgeS004G018082P06LogY * q11EdgeS004G018082P06LogY) = N3.frac (4448659318505771274361) (1066703430490562651132025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P06LogY ^ 2) = (q11EdgeS004G018082P06LogY * q11EdgeS004G018082P06LogY) := pow_two q11EdgeS004G018082P06LogY
  have hBridge10 : (q11EdgeS004G018082P06LogY ^ 2) = N3.frac (4448659318505771274361) (1066703430490562651132025) := hBridge9.trans hBridge8
  have hInt11 : (1213755121140296270996972588188874840510956755395302027486743045672515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1066703430490562651132025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1294716751495842473540336080931287181228381559985733019897600067528155359935954343443835750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (88041502457370530755516536016610732908940381466243011149951907881 : Int) * (4448659318505771274361 : Int) * (1294716751495842473540336080931287181228381559985733019897600067528155359935954343443835750390625 : Int) = (391666650322230172318655624270762482286096438563701451308966643698909393670836649139041 : Int) * 1213755121140296270996972588188874840510956755395302027486743045672515625 * 1066703430490562651132025 := rfl
  have hBridge15 : (q11EdgeS004G018082P06LogP3 * (q11EdgeS004G018082P06LogY ^ 2)) = N3.frac (391666650322230172318655624270762482286096438563701451308966643698909393670836649139041) (1294716751495842473540336080931287181228381559985733019897600067528155359935954343443835750390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1294716751495842473540336080931287181228381559985733019897600067528155359935954343443835750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1294716751495842473540336080931287181228381559985733019897600067528155359935954343443835750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (391666650322230172318655624270762482286096438563701451308966643698909393670836649139041 : Int) * 1294716751495842473540336080931287181228381559985733019897600067528155359935954343443835750390625 = (391666650322230172318655624270762482286096438563701451308966643698909393670836649139041 : Int) * 1294716751495842473540336080931287181228381559985733019897600067528155359935954343443835750390625 := rfl
  have hBridge19 : (q11EdgeS004G018082P06LogP3 * (q11EdgeS004G018082P06LogY ^ 2)) = q11EdgeS004G018082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P06LogY ^ 2) 3 q11EdgeS004G018082P06LogP3 q11EdgeS004G018082P06LogP4 q11EdgeS004G018082P06LogP3_exact hBridge19
theorem q11EdgeS004G018082P06LogP5_exact : (q11EdgeS004G018082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G018082P06LogP5 := by
  have hBridge1 : q11EdgeS004G018082P06LogP5 = N3.frac (1742391493703930699484311533686405553048576405242011682260264583948020511521136118871064302030153800047427801) (1381078800334212479344004419296744856393111882936197647996822028676833783632938637900383271628620434857121700492197265625) := rfl
  have hBridge2 : q11EdgeS004G018082P06LogP4 = N3.frac (391666650322230172318655624270762482286096438563701451308966643698909393670836649139041) (1294716751495842473540336080931287181228381559985733019897600067528155359935954343443835750390625) := rfl
  have hBridge3 : q11EdgeS004G018082P06LogY = N3.frac (-66698270731) (1032813357045) := rfl
  have hInt4 : (1032813357045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1032813357045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1066703430490562651132025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-66698270731 : Int) * (-66698270731 : Int) * (1066703430490562651132025 : Int) = (4448659318505771274361 : Int) * 1032813357045 * 1032813357045 := rfl
  have hBridge8 : (q11EdgeS004G018082P06LogY * q11EdgeS004G018082P06LogY) = N3.frac (4448659318505771274361) (1066703430490562651132025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P06LogY ^ 2) = (q11EdgeS004G018082P06LogY * q11EdgeS004G018082P06LogY) := pow_two q11EdgeS004G018082P06LogY
  have hBridge10 : (q11EdgeS004G018082P06LogY ^ 2) = N3.frac (4448659318505771274361) (1066703430490562651132025) := hBridge9.trans hBridge8
  have hInt11 : (1294716751495842473540336080931287181228381559985733019897600067528155359935954343443835750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1066703430490562651132025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1381078800334212479344004419296744856393111882936197647996822028676833783632938637900383271628620434857121700492197265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (391666650322230172318655624270762482286096438563701451308966643698909393670836649139041 : Int) * (4448659318505771274361 : Int) * (1381078800334212479344004419296744856393111882936197647996822028676833783632938637900383271628620434857121700492197265625 : Int) = (1742391493703930699484311533686405553048576405242011682260264583948020511521136118871064302030153800047427801 : Int) * 1294716751495842473540336080931287181228381559985733019897600067528155359935954343443835750390625 * 1066703430490562651132025 := rfl
  have hBridge15 : (q11EdgeS004G018082P06LogP4 * (q11EdgeS004G018082P06LogY ^ 2)) = N3.frac (1742391493703930699484311533686405553048576405242011682260264583948020511521136118871064302030153800047427801) (1381078800334212479344004419296744856393111882936197647996822028676833783632938637900383271628620434857121700492197265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1381078800334212479344004419296744856393111882936197647996822028676833783632938637900383271628620434857121700492197265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1381078800334212479344004419296744856393111882936197647996822028676833783632938637900383271628620434857121700492197265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1742391493703930699484311533686405553048576405242011682260264583948020511521136118871064302030153800047427801 : Int) * 1381078800334212479344004419296744856393111882936197647996822028676833783632938637900383271628620434857121700492197265625 = (1742391493703930699484311533686405553048576405242011682260264583948020511521136118871064302030153800047427801 : Int) * 1381078800334212479344004419296744856393111882936197647996822028676833783632938637900383271628620434857121700492197265625 := rfl
  have hBridge19 : (q11EdgeS004G018082P06LogP4 * (q11EdgeS004G018082P06LogY ^ 2)) = q11EdgeS004G018082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P06LogY ^ 2) 4 q11EdgeS004G018082P06LogP4 q11EdgeS004G018082P06LogP5 q11EdgeS004G018082P06LogP4_exact hBridge19
theorem q11EdgeS004G018082P06LogP6_exact : (q11EdgeS004G018082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G018082P06LogP6 := by
  have hBridge1 : q11EdgeS004G018082P06LogP6 = N3.frac (7751306154951181205693543637061909323415796448521664792368109951677778111730054347857527945231573792240264415749714059151909910161) (1473201494094295275779241552477397877620708769782272505374226065495074306980819537549260603573750919345170507275510552013900381697433515869140625) := rfl
  have hBridge2 : q11EdgeS004G018082P06LogP5 = N3.frac (1742391493703930699484311533686405553048576405242011682260264583948020511521136118871064302030153800047427801) (1381078800334212479344004419296744856393111882936197647996822028676833783632938637900383271628620434857121700492197265625) := rfl
  have hBridge3 : q11EdgeS004G018082P06LogY = N3.frac (-66698270731) (1032813357045) := rfl
  have hInt4 : (1032813357045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1032813357045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1066703430490562651132025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-66698270731 : Int) * (-66698270731 : Int) * (1066703430490562651132025 : Int) = (4448659318505771274361 : Int) * 1032813357045 * 1032813357045 := rfl
  have hBridge8 : (q11EdgeS004G018082P06LogY * q11EdgeS004G018082P06LogY) = N3.frac (4448659318505771274361) (1066703430490562651132025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P06LogY ^ 2) = (q11EdgeS004G018082P06LogY * q11EdgeS004G018082P06LogY) := pow_two q11EdgeS004G018082P06LogY
  have hBridge10 : (q11EdgeS004G018082P06LogY ^ 2) = N3.frac (4448659318505771274361) (1066703430490562651132025) := hBridge9.trans hBridge8
  have hInt11 : (1381078800334212479344004419296744856393111882936197647996822028676833783632938637900383271628620434857121700492197265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1066703430490562651132025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1473201494094295275779241552477397877620708769782272505374226065495074306980819537549260603573750919345170507275510552013900381697433515869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1742391493703930699484311533686405553048576405242011682260264583948020511521136118871064302030153800047427801 : Int) * (4448659318505771274361 : Int) * (1473201494094295275779241552477397877620708769782272505374226065495074306980819537549260603573750919345170507275510552013900381697433515869140625 : Int) = (7751306154951181205693543637061909323415796448521664792368109951677778111730054347857527945231573792240264415749714059151909910161 : Int) * 1381078800334212479344004419296744856393111882936197647996822028676833783632938637900383271628620434857121700492197265625 * 1066703430490562651132025 := rfl
  have hBridge15 : (q11EdgeS004G018082P06LogP5 * (q11EdgeS004G018082P06LogY ^ 2)) = N3.frac (7751306154951181205693543637061909323415796448521664792368109951677778111730054347857527945231573792240264415749714059151909910161) (1473201494094295275779241552477397877620708769782272505374226065495074306980819537549260603573750919345170507275510552013900381697433515869140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1473201494094295275779241552477397877620708769782272505374226065495074306980819537549260603573750919345170507275510552013900381697433515869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1473201494094295275779241552477397877620708769782272505374226065495074306980819537549260603573750919345170507275510552013900381697433515869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7751306154951181205693543637061909323415796448521664792368109951677778111730054347857527945231573792240264415749714059151909910161 : Int) * 1473201494094295275779241552477397877620708769782272505374226065495074306980819537549260603573750919345170507275510552013900381697433515869140625 = (7751306154951181205693543637061909323415796448521664792368109951677778111730054347857527945231573792240264415749714059151909910161 : Int) * 1473201494094295275779241552477397877620708769782272505374226065495074306980819537549260603573750919345170507275510552013900381697433515869140625 := rfl
  have hBridge19 : (q11EdgeS004G018082P06LogP5 * (q11EdgeS004G018082P06LogY ^ 2)) = q11EdgeS004G018082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P06LogY ^ 2) 5 q11EdgeS004G018082P06LogP5 q11EdgeS004G018082P06LogP6 q11EdgeS004G018082P06LogP5_exact hBridge19
def q11EdgeS004G018082P06LogPositive : QI := ⟨((619914286577 : Rat) / 1099511627776), ((619914286579 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G018082P06LogPositive_exact : logPos q11EdgeS004G018082P06LogArgument q11EdgeS004G018082P06LogK = q11EdgeS004G018082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G018082P06LogArgument q11EdgeS004G018082P06LogK q11EdgeS004G018082P06LogDown q11EdgeS004G018082P06LogUp q11EdgeS004G018082P06LogY q11EdgeS004G018082P06LogH0 q11EdgeS004G018082P06LogP6 q11EdgeS004G018082P06LogPositive
    q11EdgeS004G018082P06LogDown_exact q11EdgeS004G018082P06LogUp_exact q11EdgeS004G018082P06LogY_exact q11EdgeS004G018082P06LogH0_exact q11EdgeS004G018082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082P06LogDown = N3.frac (483057543157) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G018082P06LogUp = N3.frac (966115086315) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G018082P06LogY = N3.frac (-66698270731) (1032813357045) := rfl
  have hBridge7 : q11EdgeS004G018082P06LogH0 = N3.frac (11832363592509958274987265106025307691743659903690877075631077382312085099955742427989098620935049033536326012547698675548) (11815896402859373434387593365094372660252179442898579877306144023124022371081808346481056879489308164888707881988798828125) := rfl
  have hBridge8 : q11EdgeS004G018082P06LogP6 = N3.frac (7751306154951181205693543637061909323415796448521664792368109951677778111730054347857527945231573792240264415749714059151909910161) (1473201494094295275779241552477397877620708769782272505374226065495074306980819537549260603573750919345170507275510552013900381697433515869140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (483057543157 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 483057543156 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G018082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1032813357045 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1032813357044 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-66698270731 : Int) * 1 < (0 : Int) * 1032813357045 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66698270730 rfl
  have hBridge16 : q11EdgeS004G018082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G018082P06LogY) = N3.frac (66698270731) (1032813357045) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-66698270731) (1032813357045))
  have hInt18 : (1032813357045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (11815896402859373434387593365094372660252179442898579877306144023124022371081808346481056879489308164888707881988798828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12203615630333129213815141347101487350473320686697820168543642819726983653460683206658400868204944370963234786409203008762943212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-66698270731 : Int) * (11832363592509958274987265106025307691743659903690877075631077382312085099955742427989098620935049033536326012547698675548 : Int) * (12203615630333129213815141347101487350473320686697820168543642819726983653460683206658400868204944370963234786409203008762943212890625 : Int) = (-789198190280856960838614353618945391761495321709163505325283161922662242729959304580120171735784644805565770707984109312710633785588 : Int) * 1032813357045 * 11815896402859373434387593365094372660252179442898579877306144023124022371081808346481056879489308164888707881988798828125 := rfl
  have hBridge22 : (q11EdgeS004G018082P06LogY * q11EdgeS004G018082P06LogH0) = N3.frac (-789198190280856960838614353618945391761495321709163505325283161922662242729959304580120171735784644805565770707984109312710633785588) (12203615630333129213815141347101487350473320686697820168543642819726983653460683206658400868204944370963234786409203008762943212890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (12203615630333129213815141347101487350473320686697820168543642819726983653460683206658400868204944370963234786409203008762943212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12203615630333129213815141347101487350473320686697820168543642819726983653460683206658400868204944370963234786409203008762943212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-789198190280856960838614353618945391761495321709163505325283161922662242729959304580120171735784644805565770707984109312710633785588 : Int) * (12203615630333129213815141347101487350473320686697820168543642819726983653460683206658400868204944370963234786409203008762943212890625 : Int) = (-1578396380561713921677228707237890783522990643418327010650566323845324485459918609160240343471569289611131541415968218625421267571176 : Int) * 1 * 12203615630333129213815141347101487350473320686697820168543642819726983653460683206658400868204944370963234786409203008762943212890625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G018082P06LogY * q11EdgeS004G018082P06LogH0)) = N3.frac (-1578396380561713921677228707237890783522990643418327010650566323845324485459918609160240343471569289611131541415968218625421267571176) (12203615630333129213815141347101487350473320686697820168543642819726983653460683206658400868204944370963234786409203008762943212890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1032813357045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1473201494094295275779241552477397877620708769782272505374226065495074306980819537549260603573750919345170507275510552013900381697433515869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1521542180719238845561042546138138838471602301731100920004557226722709734904587105001576276034568611251540584727145649941797538725133184985504409825439453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (66698270731 : Int) * (7751306154951181205693543637061909323415796448521664792368109951677778111730054347857527945231573792240264415749714059151909910161 : Int) * (1521542180719238845561042546138138838471602301731100920004557226722709734904587105001576276034568611251540584727145649941797538725133184985504409825439453125 : Int) = (516998716441800520145586972123517633460959829205486303040199100167779772172717131682745048707453649284045503000699968653151035443640265797691 : Int) * 1032813357045 * 1473201494094295275779241552477397877620708769782272505374226065495074306980819537549260603573750919345170507275510552013900381697433515869140625 := rfl
  have hBridge32 : ((-q11EdgeS004G018082P06LogY) * q11EdgeS004G018082P06LogP6) = N3.frac (516998716441800520145586972123517633460959829205486303040199100167779772172717131682745048707453649284045503000699968653151035443640265797691) (1521542180719238845561042546138138838471602301731100920004557226722709734904587105001576276034568611251540584727145649941797538725133184985504409825439453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1032813357045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1032813357045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1066703430490562651132025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-66698270731 : Int) * (-66698270731 : Int) * (1066703430490562651132025 : Int) = (4448659318505771274361 : Int) * 1032813357045 * 1032813357045 := rfl
  have hBridge37 : (q11EdgeS004G018082P06LogY * q11EdgeS004G018082P06LogY) = N3.frac (4448659318505771274361) (1066703430490562651132025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G018082P06LogY ^ 2) = (q11EdgeS004G018082P06LogY * q11EdgeS004G018082P06LogY) := pow_two q11EdgeS004G018082P06LogY
  have hBridge39 : (q11EdgeS004G018082P06LogY ^ 2) = N3.frac (4448659318505771274361) (1066703430490562651132025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1066703430490562651132025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1066703430490562651132025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1066703430490562651132025 - (4448659318505771274361 : Int) * 1) * (1066703430490562651132025 : Int) = (1062254771172056879857664 : Int) * 1 * 1066703430490562651132025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G018082P06LogY ^ 2)) = N3.frac (1062254771172056879857664) (1066703430490562651132025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1521542180719238845561042546138138838471602301731100920004557226722709734904587105001576276034568611251540584727145649941797538725133184985504409825439453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1066703430490562651132025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1515196628049886931112305931444706573605208948725034030879233807434075107700386836470951497331100495364090184476482817921278170140265391053812531200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1062254771172056879857664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (516998716441800520145586972123517633460959829205486303040199100167779772172717131682745048707453649284045503000699968653151035443640265797691 : Int) * 1066703430490562651132025 * (1515196628049886931112305931444706573605208948725034030879233807434075107700386836470951497331100495364090184476482817921278170140265391053812531200000000000 : Int) = (516998716441800520145586972123517633460959829205486303040199100167779772172717131682745048707453649284045503000699968653151035443640265797691 : Int) * 1521542180719238845561042546138138838471602301731100920004557226722709734904587105001576276034568611251540584727145649941797538725133184985504409825439453125 * (1062254771172056879857664 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G018082P06LogY) * q11EdgeS004G018082P06LogP6) / ((1 : Rat) - (q11EdgeS004G018082P06LogY ^ 2))) = N3.frac (516998716441800520145586972123517633460959829205486303040199100167779772172717131682745048707453649284045503000699968653151035443640265797691) (1515196628049886931112305931444706573605208948725034030879233807434075107700386836470951497331100495364090184476482817921278170140265391053812531200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1515196628049886931112305931444706573605208948725034030879233807434075107700386836470951497331100495364090184476482817921278170140265391053812531200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (757598314024943465556152965722353286802604474362517015439616903717037553850193418235475748665550247682045092238241408960639085070132695526906265600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (516998716441800520145586972123517633460959829205486303040199100167779772172717131682745048707453649284045503000699968653151035443640265797691 : Int) * (757598314024943465556152965722353286802604474362517015439616903717037553850193418235475748665550247682045092238241408960639085070132695526906265600000000000 : Int) = (516998716441800520145586972123517633460959829205486303040199100167779772172717131682745048707453649284045503000699968653151035443640265797691 : Int) * 1 * 1515196628049886931112305931444706573605208948725034030879233807434075107700386836470951497331100495364090184476482817921278170140265391053812531200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G018082P06LogY) * q11EdgeS004G018082P06LogP6) / ((1 : Rat) - (q11EdgeS004G018082P06LogY ^ 2)))) = N3.frac (516998716441800520145586972123517633460959829205486303040199100167779772172717131682745048707453649284045503000699968653151035443640265797691) (757598314024943465556152965722353286802604474362517015439616903717037553850193418235475748665550247682045092238241408960639085070132695526906265600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G018082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G018082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G018082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G018082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((966115086315 : Int) * 549755813888 - (483057543157 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G018082P06LogUp - q11EdgeS004G018082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (966115086314 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (483057543157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (966115086314 : Int) = (1 : Int) * 1099511627776 * (483057543157 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G018082P06LogUp - q11EdgeS004G018082P06LogDown) / q11EdgeS004G018082P06LogDown) = N3.frac (1) (966115086314) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (12203615630333129213815141347101487350473320686697820168543642819726983653460683206658400868204944370963234786409203008762943212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (757598314024943465556152965722353286802604474362517015439616903717037553850193418235475748665550247682045092238241408960639085070132695526906265600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1666716290854875624223536524589177230965729843597537433967157188177482618470425520118046647064210544900499202924131099713405987154291930159193784320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1578396380561713921677228707237890783522990643418327010650566323845324485459918609160240343471569289611131541415968218625421267571176 : Int) * 757598314024943465556152965722353286802604474362517015439616903717037553850193418235475748665550247682045092238241408960639085070132695526906265600000000000 - (516998716441800520145586972123517633460959829205486303040199100167779772172717131682745048707453649284045503000699968653151035443640265797691 : Int) * 12203615630333129213815141347101487350473320686697820168543642819726983653460683206658400868204944370963234786409203008762943212890625) * (1666716290854875624223536524589177230965729843597537433967157188177482618470425520118046647064210544900499202924131099713405987154291930159193784320000000000 : Int) = (-215570453921022224067340676321557912889759227723337576189132543193662302341444685890273982407501490785796848276781464918518223303258539350639802159282209717 : Int) * 12203615630333129213815141347101487350473320686697820168543642819726983653460683206658400868204944370963234786409203008762943212890625 * 757598314024943465556152965722353286802604474362517015439616903717037553850193418235475748665550247682045092238241408960639085070132695526906265600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G018082P06LogY * q11EdgeS004G018082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G018082P06LogY) * q11EdgeS004G018082P06LogP6) / ((1 : Rat) - (q11EdgeS004G018082P06LogY ^ 2))))) = N3.frac (-215570453921022224067340676321557912889759227723337576189132543193662302341444685890273982407501490785796848276781464918518223303258539350639802159282209717) (1666716290854875624223536524589177230965729843597537433967157188177482618470425520118046647064210544900499202924131099713405987154291930159193784320000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G018082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1666716290854875624223536524589177230965729843597537433967157188177482618470425520118046647064210544900499202924131099713405987154291930159193784320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (81382631389398223839039869364705919480748527519411007517927597078978643480001246099513996438682155512719687642779838853193651716518160652304384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-215570453921022224067340676321557912889759227723337576189132543193662302341444685890273982407501490785796848276781464918518223303258539350639802159282209717 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1666716290854875624223536524589177230965729843597537433967157188177482618470425520118046647064210544900499202924131099713405987154291930159193784320000000000) * (81382631389398223839039869364705919480748527519411007517927597078978643480001246099513996438682155512719687642779838853193651716518160652304384000000000000000000000 : Int) = (45884240423748270181007385457682134907687146650912764751274061977063923422864398236872319103499224389367984524095310471545039291638219357227179817782711206607693503 : Int) * 1666716290854875624223536524589177230965729843597537433967157188177482618470425520118046647064210544900499202924131099713405987154291930159193784320000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G018082P06LogY * q11EdgeS004G018082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G018082P06LogY) * q11EdgeS004G018082P06LogP6) / ((1 : Rat) - (q11EdgeS004G018082P06LogY ^ 2))))) + ((q11EdgeS004G018082P06LogK : Rat) * L2.lo)) = N3.frac (45884240423748270181007385457682134907687146650912764751274061977063923422864398236872319103499224389367984524095310471545039291638219357227179817782711206607693503) (81382631389398223839039869364705919480748527519411007517927597078978643480001246099513996438682155512719687642779838853193651716518160652304384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (12203615630333129213815141347101487350473320686697820168543642819726983653460683206658400868204944370963234786409203008762943212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (757598314024943465556152965722353286802604474362517015439616903717037553850193418235475748665550247682045092238241408960639085070132695526906265600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1190511636324911160159668946135126593546949888283955309976540848698201870336018228655747605045864674928928002088665071223861419395922807256566988800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1578396380561713921677228707237890783522990643418327010650566323845324485459918609160240343471569289611131541415968218625421267571176 : Int) * 757598314024943465556152965722353286802604474362517015439616903717037553850193418235475748665550247682045092238241408960639085070132695526906265600000000000 + (516998716441800520145586972123517633460959829205486303040199100167779772172717131682745048707453649284045503000699968653151035443640265797691 : Int) * 12203615630333129213815141347101487350473320686697820168543642819726983653460683206658400868204944370963234786409203008762943212890625) * (1190511636324911160159668946135126593546949888283955309976540848698201870336018228655747605045864674928928002088665071223861419395922807256566988800000000000 : Int) = (-153978895657871392337848808856620908790772774461250248547060027895663518189574248328054587465801490505416096771946153655932157302426046775774178672937642769 : Int) * 12203615630333129213815141347101487350473320686697820168543642819726983653460683206658400868204944370963234786409203008762943212890625 * 757598314024943465556152965722353286802604474362517015439616903717037553850193418235475748665550247682045092238241408960639085070132695526906265600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G018082P06LogY * q11EdgeS004G018082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G018082P06LogY) * q11EdgeS004G018082P06LogP6) / ((1 : Rat) - (q11EdgeS004G018082P06LogY ^ 2))))) = N3.frac (-153978895657871392337848808856620908790772774461250248547060027895663518189574248328054587465801490505416096771946153655932157302426046775774178672937642769) (1190511636324911160159668946135126593546949888283955309976540848698201870336018228655747605045864674928928002088665071223861419395922807256566988800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1190511636324911160159668946135126593546949888283955309976540848698201870336018228655747605045864674928928002088665071223861419395922807256566988800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (966115086314 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (8333581454274378121117682622945886154828649217987687169835785940887413092352127600590233235321052724502496014620655498567029935771459650795968921600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-153978895657871392337848808856620908790772774461250248547060027895663518189574248328054587465801490505416096771946153655932157302426046775774178672937642769 : Int) * 966115086314 + (1 : Int) * 1190511636324911160159668946135126593546949888283955309976540848698201870336018228655747605045864674928928002088665071223861419395922807256566988800000000000) * (8333581454274378121117682622945886154828649217987687169835785940887413092352127600590233235321052724502496014620655498567029935771459650795968921600000000000 : Int) = (-1077852269596473878109360095092975316757740585515487000680090154607236263720438827375914691289643975562079366671022801875703868664144754262060236310563499383 : Int) * 1190511636324911160159668946135126593546949888283955309976540848698201870336018228655747605045864674928928002088665071223861419395922807256566988800000000000 * 966115086314 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G018082P06LogY * q11EdgeS004G018082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G018082P06LogY) * q11EdgeS004G018082P06LogP6) / ((1 : Rat) - (q11EdgeS004G018082P06LogY ^ 2))))) + ((q11EdgeS004G018082P06LogUp - q11EdgeS004G018082P06LogDown) / q11EdgeS004G018082P06LogDown)) = N3.frac (-1077852269596473878109360095092975316757740585515487000680090154607236263720438827375914691289643975562079366671022801875703868664144754262060236310563499383) (8333581454274378121117682622945886154828649217987687169835785940887413092352127600590233235321052724502496014620655498567029935771459650795968921600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G018082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (8333581454274378121117682622945886154828649217987687169835785940887413092352127600590233235321052724502496014620655498567029935771459650795968921600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (81382631389398223839039869364705919480748527519411007517927597078978643480001246099513996438682155512719687642779838853193651716518160652304384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1077852269596473878109360095092975316757740585515487000680090154607236263720438827375914691289643975562079366671022801875703868664144754262060236310563499383 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 8333581454274378121117682622945886154828649217987687169835785940887413092352127600590233235321052724502496014620655498567029935771459650795968921600000000000) * (81382631389398223839039869364705919480748527519411007517927597078978643480001246099513996438682155512719687642779838853193651716518160652304384000000000000000000000 : Int) = (45884240423832618249715167371442766019134150906031385517098292549125084899003269213594415137095079916394303937652005544214861009087131446970400564087584339935779137 : Int) * 8333581454274378121117682622945886154828649217987687169835785940887413092352127600590233235321052724502496014620655498567029935771459650795968921600000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G018082P06LogY * q11EdgeS004G018082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G018082P06LogY) * q11EdgeS004G018082P06LogP6) / ((1 : Rat) - (q11EdgeS004G018082P06LogY ^ 2))))) + ((q11EdgeS004G018082P06LogUp - q11EdgeS004G018082P06LogDown) / q11EdgeS004G018082P06LogDown)) + ((q11EdgeS004G018082P06LogK : Rat) * L2.hi)) = N3.frac (45884240423832618249715167371442766019134150906031385517098292549125084899003269213594415137095079916394303937652005544214861009087131446970400564087584339935779137) (81382631389398223839039869364705919480748527519411007517927597078978643480001246099513996438682155512719687642779838853193651716518160652304384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (81382631389398223839039869364705919480748527519411007517927597078978643480001246099513996438682155512719687642779838853193651716518160652304384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (619914286577 : Int) * 81382631389398223839039869364705919480748527519411007517927597078978643480001246099513996438682155512719687642779838853193651716518160652304384000000000000000000000 ≤ (45884240423748270181007385457682134907687146650912764751274061977063923422864398236872319103499224389367984524095310471545039291638219357227179817782711206607693503 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63034341454317846173006618028896386358994563133029773534108323154443039090964951852766065179279477892264882580015839376249543921463752870670301847742130528429539328 rfl
  have hInt115 : (45884240423748270181007385457682134907687146650912764751274061977063923422864398236872319103499224389367984524095310471545039291638219357227179817782711206607693503 : Int) * 1099511627776 < ((619914286577 : Int)+1) * 81382631389398223839039869364705919480748527519411007517927597078978643480001246099513996438682155512719687642779838853193651716518160652304384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18348289935080377666033251335809533121753964386381233983819273924535604389036294246747931259402677620454805062763999476944107795054407781634082152257869471570460671 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G018082P06LogY * q11EdgeS004G018082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G018082P06LogY) * q11EdgeS004G018082P06LogP6) / ((1 : Rat) - (q11EdgeS004G018082P06LogY ^ 2))))) + ((q11EdgeS004G018082P06LogK : Rat) * L2.lo))) = N3.frac (619914286577) 1099511627776 := root129_rdn_cert (619914286577 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (81382631389398223839039869364705919480748527519411007517927597078978643480001246099513996438682155512719687642779838853193651716518160652304384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((619914286579 : Int)-1) * 81382631389398223839039869364705919480748527519411007517927597078978643480001246099513996438682155512719687642779838853193651716518160652304384000000000000000000000 < (45884240423832618249715167371442766019134150906031385517098292549125084899003269213594415137095079916394303937652005544214861009087131446970400564087584339935779137 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74393392389574803211330715636354182182519133813054232605892048134097406653518520438824361788632141573376715951310287267025166118840028848930513834475042225690509311 rfl
  have hInt119 : (45884240423832618249715167371442766019134150906031385517098292549125084899003269213594415137095079916394303937652005544214861009087131446970400564087584339935779137 : Int) * 1099511627776 ≤ (619914286579 : Int) * 81382631389398223839039869364705919480748527519411007517927597078978643480001246099513996438682155512719687642779838853193651716518160652304384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6989238999823420627709153728351737298229393706356774912035548944881236826482725660689634650050013939342971691469551586168485597678131803373870165524957774309490688 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G018082P06LogY * q11EdgeS004G018082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G018082P06LogY) * q11EdgeS004G018082P06LogP6) / ((1 : Rat) - (q11EdgeS004G018082P06LogY ^ 2))))) + ((q11EdgeS004G018082P06LogUp - q11EdgeS004G018082P06LogDown) / q11EdgeS004G018082P06LogDown)) + ((q11EdgeS004G018082P06LogK : Rat) * L2.hi))) = N3.frac (619914286579) 1099511627776 := root129_rup_cert (619914286579 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G018082P06LogPositive.lo = N3.frac (619914286577) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G018082P06LogPositive.hi = N3.frac (619914286579) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (619914286577 : Int) * 1099511627776 = (619914286577 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G018082P06LogY * q11EdgeS004G018082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G018082P06LogY) * q11EdgeS004G018082P06LogP6) / ((1 : Rat) - (q11EdgeS004G018082P06LogY ^ 2))))) + ((q11EdgeS004G018082P06LogK : Rat) * L2.lo))) = q11EdgeS004G018082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (619914286579 : Int) * 1099511627776 = (619914286579 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G018082P06LogY * q11EdgeS004G018082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G018082P06LogY) * q11EdgeS004G018082P06LogP6) / ((1 : Rat) - (q11EdgeS004G018082P06LogY ^ 2))))) + ((q11EdgeS004G018082P06LogUp - q11EdgeS004G018082P06LogDown) / q11EdgeS004G018082P06LogDown)) + ((q11EdgeS004G018082P06LogK : Rat) * L2.hi))) = q11EdgeS004G018082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G018082P06LogValue : QI := ⟨((619914286577 : Rat) / 1099511627776), ((619914286579 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G018082P06LogValue_exact : logI q11EdgeS004G018082P06LogArgument = q11EdgeS004G018082P06LogValue := by
  refine q11LogI082_exact q11EdgeS004G018082P06LogArgument q11EdgeS004G018082P06LogK q11EdgeS004G018082P06LogPositive q11EdgeS004G018082P06LogValue q11EdgeS004G018082P06LogK_exact q11EdgeS004G018082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082P06LogArgument = N3.frac (3573408503942539224332599801088892734363041) (2033403813136092531312791050808226025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2033403813136092531312791050808226025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2033403813136092531312791050808226024999999 rfl
  have hInt7 : (0 : Int) * 2033403813136092531312791050808226025000000 < (3573408503942539224332599801088892734363041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3573408503942539224332599801088892734363040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G018082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G018082P06LogPositive.lo = N3.frac (619914286577) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G018082P06LogPositive.hi = N3.frac (619914286579) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G018082P06LogValue.lo = N3.frac (619914286577) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G018082P06LogValue.hi = N3.frac (619914286579) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (619914286577 : Int) * 1099511627776 = (619914286577 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G018082P06LogPositive.lo = q11EdgeS004G018082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (619914286579 : Int) * 1099511627776 = (619914286579 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G018082P06LogPositive.hi = q11EdgeS004G018082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G018082P06AtanMagnitude : Rat := ((1555593912926980750929 : Rat) / 1074027970775000000000)
def q11EdgeS004G018082P06AtanReduced : Rat := ((1074027970775000000000 : Rat) / 1555593912926980750929)
def q11EdgeS004G018082P06AtanRatio : Rat := ((-370669855680942252787 : Rat) / 9444459564032923003716)
def q11EdgeS004G018082P06AtanDown : Rat := ((-43152899711 : Rat) / 1099511627776)
def q11EdgeS004G018082P06AtanUp : Rat := ((-21576449855 : Rat) / 549755813888)
def q11EdgeS004G018082P06AtanIndex : Nat := 3
theorem q11EdgeS004G018082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G018082P06AtanArgument = q11EdgeS004G018082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS004G018082P06AtanArgument = N3.frac (1555593912926980750929) (1074027970775000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1074027970775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1074027970774999999999 rfl
  have hInt5 : (0 : Int) * 1074027970775000000000 ≤ (1555593912926980750929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1555593912926980750929 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G018082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G018082P06AtanMagnitude = N3.frac (1555593912926980750929) (1074027970775000000000) := rfl
  have hInt8 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1555593912926980750929 : Int) * 1074027970775000000000 = (1555593912926980750929 : Int) * 1074027970775000000000 := rfl
  have hBridge11 : q11EdgeS004G018082P06AtanArgument = q11EdgeS004G018082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G018082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS004G018082P06AtanMagnitude = q11EdgeS004G018082P06AtanReduced := by
  have hBridge1 : q11EdgeS004G018082P06AtanMagnitude = N3.frac (1555593912926980750929) (1074027970775000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1074027970775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1074027970774999999999 rfl
  have hInt5 : (1 : Int) * 1074027970775000000000 < (1555593912926980750929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 481565942151980750928 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G018082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1555593912926980750929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1555593912926980750929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1074027970775000000000 * (1555593912926980750929 : Int) = (1074027970775000000000 : Int) * 1 * (1555593912926980750929 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G018082P06AtanMagnitude) = N3.frac (1074027970775000000000) (1555593912926980750929) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G018082P06AtanReduced = N3.frac (1074027970775000000000) (1555593912926980750929) := rfl
  have hInt14 : (1555593912926980750929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1555593912926980750929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1074027970775000000000 : Int) * 1555593912926980750929 = (1074027970775000000000 : Int) * 1555593912926980750929 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G018082P06AtanMagnitude) = q11EdgeS004G018082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G018082P06AtanIndex_exact : atIdx q11EdgeS004G018082P06AtanReduced = q11EdgeS004G018082P06AtanIndex := by
  have hBridge1 : q11EdgeS004G018082P06AtanReduced = N3.frac (1074027970775000000000) (1555593912926980750929) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1555593912926980750929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1555593912926980750928 rfl
  have hInt12 : (1 : Int) * 1555593912926980750929 ≤ (1074027970775000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7036629853273019249071 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G018082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (1555593912926980750929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1555593912926980750928 rfl
  have hInt24 : (3 : Int) * 1555593912926980750929 ≤ (1074027970775000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3925442027419057747213 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G018082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (1555593912926980750929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1555593912926980750928 rfl
  have hInt36 : (5 : Int) * 1555593912926980750929 ≤ (1074027970775000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 814254201565096245355 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G018082P06AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G018082P06AtanIndex]
theorem q11EdgeS004G018082P06AtanRatio_exact : (q11EdgeS004G018082P06AtanReduced - (q11EdgeS004G018082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS004G018082P06AtanReduced * ((q11EdgeS004G018082P06AtanIndex : Rat) / 4)) = q11EdgeS004G018082P06AtanRatio := by
  have hBridge1 : q11EdgeS004G018082P06AtanReduced = N3.frac (1074027970775000000000) (1555593912926980750929) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G018082P06AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G018082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G018082P06AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G018082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1555593912926980750929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6222375651707923003716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1074027970775000000000 : Int) * 4 - (3 : Int) * 1555593912926980750929) * (6222375651707923003716 : Int) = (-370669855680942252787 : Int) * 1555593912926980750929 * 4 := rfl
  have hBridge16 : (q11EdgeS004G018082P06AtanReduced - ((q11EdgeS004G018082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-370669855680942252787) (6222375651707923003716) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1555593912926980750929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (518531304308993583643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1074027970775000000000 : Int) * (3 : Int) * (518531304308993583643 : Int) = (268506992693750000000 : Int) * 1555593912926980750929 * 4 := rfl
  have hBridge22 : (q11EdgeS004G018082P06AtanReduced * ((q11EdgeS004G018082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (268506992693750000000) (518531304308993583643) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (518531304308993583643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (518531304308993583643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 518531304308993583643 + (268506992693750000000 : Int) * 1) * (518531304308993583643 : Int) = (787038297002743583643 : Int) * 1 * 518531304308993583643 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G018082P06AtanReduced * ((q11EdgeS004G018082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (787038297002743583643) (518531304308993583643) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6222375651707923003716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (518531304308993583643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9444459564032923003716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (787038297002743583643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-370669855680942252787 : Int) * 518531304308993583643 * (9444459564032923003716 : Int) = (-370669855680942252787 : Int) * 6222375651707923003716 * (787038297002743583643 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G018082P06AtanReduced - ((q11EdgeS004G018082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G018082P06AtanReduced * ((q11EdgeS004G018082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-370669855680942252787) (9444459564032923003716) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G018082P06AtanRatio = N3.frac (-370669855680942252787) (9444459564032923003716) := rfl
  have hInt35 : (9444459564032923003716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9444459564032923003716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-370669855680942252787 : Int) * 9444459564032923003716 = (-370669855680942252787 : Int) * 9444459564032923003716 := rfl
  have hBridge38 : ((q11EdgeS004G018082P06AtanReduced - ((q11EdgeS004G018082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G018082P06AtanReduced * ((q11EdgeS004G018082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G018082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G018082P06AtanDown_exact : rdn q11EdgeS004G018082P06AtanRatio = q11EdgeS004G018082P06AtanDown := by
  have hBridge1 : q11EdgeS004G018082P06AtanRatio = N3.frac (-370669855680942252787) (9444459564032923003716) := rfl
  have hInt2 : 0 < (9444459564032923003716 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-43152899711 : Int) * 9444459564032923003716 ≤ (-370669855680942252787 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4059691818250585714364 rfl
  have hInt4 : (-370669855680942252787 : Int) * 1099511627776 < ((-43152899711 : Int)+1) * 9444459564032923003716 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5384767745782337289351 rfl
  have hBridge5 : (rdn q11EdgeS004G018082P06AtanRatio) = N3.frac (-43152899711) 1099511627776 := root129_rdn_cert (-43152899711 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G018082P06AtanDown = N3.frac (-43152899711) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-43152899711 : Int) * 1099511627776 = (-43152899711 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G018082P06AtanRatio) = q11EdgeS004G018082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G018082P06AtanUp_exact : rup q11EdgeS004G018082P06AtanRatio = q11EdgeS004G018082P06AtanUp := by
  have hBridge1 : q11EdgeS004G018082P06AtanRatio = N3.frac (-370669855680942252787) (9444459564032923003716) := rfl
  have hInt2 : 0 < (9444459564032923003716 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-43152899710 : Int)-1) * 9444459564032923003716 < (-370669855680942252787 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4059691818250585714363 rfl
  have hInt4 : (-370669855680942252787 : Int) * 1099511627776 ≤ (-43152899710 : Int) * 9444459564032923003716 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5384767745782337289352 rfl
  have hBridge5 : (rup q11EdgeS004G018082P06AtanRatio) = N3.frac (-43152899710) 1099511627776 := root129_rup_cert (-43152899710 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G018082P06AtanUp = N3.frac (-21576449855) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-43152899710 : Int) * 549755813888 = (-21576449855 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G018082P06AtanRatio) = q11EdgeS004G018082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G018082P06AtanH0 : Rat := ((8942905967554936789079513479867791053137213906382460776286169337320059483192257002726616418367525260423864912216733833349573 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G018082P06AtanH1 : Rat := ((2464787441258883355013402144346474904884862828411208647340952395134488151810134884125175290753959227 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G018082P06AtanH2 : Rat := ((1223079451423940467202362167057178370452127321548279453942964847701779786693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G018082P06AtanH3 : Rat := ((144515535948450064999564135539143045892626973194815 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G018082P06AtanH4 : Rat := ((13281424460979712306816247 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G018082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G018082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G018082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G018082P06AtanP1 : Rat := ((1862172753467623883521 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G018082P06AtanP2 : Rat := ((3467687363757191918308375903065261775357441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G018082P06AtanP3 : Rat := ((6457432926332615929942496128902978179536706625306194658324629761 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G018082P06AtanP4 : Rat := ((12024855652761303462540706513377760652496916910737453499542403131611251093363314068481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G018082P06AtanP5 : Rat := ((22392358560953238219831550014964965212568068063315254274730667189310515323119627902442904572286899761401601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G018082P06AtanP6 : Rat := ((41698439998084611591556200935662774604875972204812892624993957371514285338483118913186697589292605993588270011397417957726917121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G018082P06AtanH6_exact : hsum (-q11EdgeS004G018082P06AtanDown ^ 2) 6 0 = q11EdgeS004G018082P06AtanH6 := by
  have hBridge1 : q11EdgeS004G018082P06AtanDown = N3.frac (-43152899711) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43152899711 : Int) * (-43152899711 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1862172753467623883521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082P06AtanDown * q11EdgeS004G018082P06AtanDown) = N3.frac (1862172753467623883521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P06AtanDown ^ 2) = (q11EdgeS004G018082P06AtanDown * q11EdgeS004G018082P06AtanDown) := pow_two q11EdgeS004G018082P06AtanDown
  have hBridge8 : (q11EdgeS004G018082P06AtanDown ^ 2) = N3.frac (1862172753467623883521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082P06AtanDown ^ 2)) = N3.frac (-1862172753467623883521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1862172753467623883521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G018082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G018082P06AtanH5_exact : hsum (-q11EdgeS004G018082P06AtanDown ^ 2) 5 1 = q11EdgeS004G018082P06AtanH5 := by
  have hBridge1 : q11EdgeS004G018082P06AtanDown = N3.frac (-43152899711) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43152899711 : Int) * (-43152899711 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1862172753467623883521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082P06AtanDown * q11EdgeS004G018082P06AtanDown) = N3.frac (1862172753467623883521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P06AtanDown ^ 2) = (q11EdgeS004G018082P06AtanDown * q11EdgeS004G018082P06AtanDown) := pow_two q11EdgeS004G018082P06AtanDown
  have hBridge8 : (q11EdgeS004G018082P06AtanDown ^ 2) = N3.frac (1862172753467623883521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082P06AtanDown ^ 2)) = N3.frac (-1862172753467623883521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1862172753467623883521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1862172753467623883521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G018082P06AtanDown ^ 2)) * q11EdgeS004G018082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G018082P06AtanDown ^ 2)) * q11EdgeS004G018082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G018082P06AtanDown ^ 2)) * q11EdgeS004G018082P06AtanH6)) = q11EdgeS004G018082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082P06AtanDown ^ 2) 5 0 q11EdgeS004G018082P06AtanH6 q11EdgeS004G018082P06AtanH5 q11EdgeS004G018082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5803e0a7c1df4de6 : q11EdgeS004G018082P06AtanH4 = N3.frac (13281424460979712306816247) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G018082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P06AtanH4_exact : hsum (-q11EdgeS004G018082P06AtanDown ^ 2) 4 2 = q11EdgeS004G018082P06AtanH4 := by
  have hBridge1 : q11EdgeS004G018082P06AtanDown = N3.frac (-43152899711) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43152899711 : Int) * (-43152899711 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1862172753467623883521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082P06AtanDown * q11EdgeS004G018082P06AtanDown) = N3.frac (1862172753467623883521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P06AtanDown ^ 2) = (q11EdgeS004G018082P06AtanDown * q11EdgeS004G018082P06AtanDown) := pow_two q11EdgeS004G018082P06AtanDown
  have hBridge8 : (q11EdgeS004G018082P06AtanDown ^ 2) = N3.frac (1862172753467623883521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082P06AtanDown ^ 2)) = N3.frac (-1862172753467623883521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1862172753467623883521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082P06AtanH4 = N3.frac (13281424460979712306816247) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5803e0a7c1df4de6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1862172753467623883521 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1862172753467623883521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G018082P06AtanDown ^ 2)) * q11EdgeS004G018082P06AtanH5) = N3.frac (-1862172753467623883521) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1862172753467623883521 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13281424460979712306816247 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G018082P06AtanDown ^ 2)) * q11EdgeS004G018082P06AtanH5)) = N3.frac (13281424460979712306816247) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13281424460979712306816247 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13281424460979712306816247 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G018082P06AtanDown ^ 2)) * q11EdgeS004G018082P06AtanH5)) = q11EdgeS004G018082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082P06AtanDown ^ 2) 4 1 q11EdgeS004G018082P06AtanH5 q11EdgeS004G018082P06AtanH4 q11EdgeS004G018082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_627b7860b1ab268a : q11EdgeS004G018082P06AtanH3 = N3.frac (144515535948450064999564135539143045892626973194815) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G018082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P06AtanH3_exact : hsum (-q11EdgeS004G018082P06AtanDown ^ 2) 3 3 = q11EdgeS004G018082P06AtanH3 := by
  have hBridge1 : q11EdgeS004G018082P06AtanDown = N3.frac (-43152899711) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43152899711 : Int) * (-43152899711 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1862172753467623883521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082P06AtanDown * q11EdgeS004G018082P06AtanDown) = N3.frac (1862172753467623883521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P06AtanDown ^ 2) = (q11EdgeS004G018082P06AtanDown * q11EdgeS004G018082P06AtanDown) := pow_two q11EdgeS004G018082P06AtanDown
  have hBridge8 : (q11EdgeS004G018082P06AtanDown ^ 2) = N3.frac (1862172753467623883521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082P06AtanDown ^ 2)) = N3.frac (-1862172753467623883521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1862172753467623883521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082P06AtanH3 = N3.frac (144515535948450064999564135539143045892626973194815) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_627b7860b1ab268a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082P06AtanH4 = N3.frac (13281424460979712306816247) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5803e0a7c1df4de6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1862172753467623883521 : Int) * (13281424460979712306816247 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-24732306758474843228666128538424721901478365687 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082P06AtanDown ^ 2)) * q11EdgeS004G018082P06AtanH4) = N3.frac (-24732306758474843228666128538424721901478365687) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-24732306758474843228666128538424721901478365687 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144515535948450064999564135539143045892626973194815 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G018082P06AtanDown ^ 2)) * q11EdgeS004G018082P06AtanH4)) = N3.frac (144515535948450064999564135539143045892626973194815) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144515535948450064999564135539143045892626973194815 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144515535948450064999564135539143045892626973194815 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G018082P06AtanDown ^ 2)) * q11EdgeS004G018082P06AtanH4)) = q11EdgeS004G018082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082P06AtanDown ^ 2) 3 2 q11EdgeS004G018082P06AtanH4 q11EdgeS004G018082P06AtanH3 q11EdgeS004G018082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_07e9866bd083c06f : q11EdgeS004G018082P06AtanH2 = N3.frac (1223079451423940467202362167057178370452127321548279453942964847701779786693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G018082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P06AtanH2_exact : hsum (-q11EdgeS004G018082P06AtanDown ^ 2) 2 4 = q11EdgeS004G018082P06AtanH2 := by
  have hBridge1 : q11EdgeS004G018082P06AtanDown = N3.frac (-43152899711) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43152899711 : Int) * (-43152899711 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1862172753467623883521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082P06AtanDown * q11EdgeS004G018082P06AtanDown) = N3.frac (1862172753467623883521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P06AtanDown ^ 2) = (q11EdgeS004G018082P06AtanDown * q11EdgeS004G018082P06AtanDown) := pow_two q11EdgeS004G018082P06AtanDown
  have hBridge8 : (q11EdgeS004G018082P06AtanDown ^ 2) = N3.frac (1862172753467623883521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082P06AtanDown ^ 2)) = N3.frac (-1862172753467623883521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1862172753467623883521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082P06AtanH2 = N3.frac (1223079451423940467202362167057178370452127321548279453942964847701779786693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_07e9866bd083c06f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082P06AtanH3 = N3.frac (144515535948450064999564135539143045892626973194815) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_627b7860b1ab268a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1862172753467623883521 : Int) * (144515535948450064999564135539143045892626973194815 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-269112893495974639772600191532832203263803797304896807061649958801143615 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082P06AtanDown ^ 2)) * q11EdgeS004G018082P06AtanH3) = N3.frac (-269112893495974639772600191532832203263803797304896807061649958801143615) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-269112893495974639772600191532832203263803797304896807061649958801143615 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223079451423940467202362167057178370452127321548279453942964847701779786693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G018082P06AtanDown ^ 2)) * q11EdgeS004G018082P06AtanH3)) = N3.frac (1223079451423940467202362167057178370452127321548279453942964847701779786693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223079451423940467202362167057178370452127321548279453942964847701779786693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223079451423940467202362167057178370452127321548279453942964847701779786693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G018082P06AtanDown ^ 2)) * q11EdgeS004G018082P06AtanH3)) = q11EdgeS004G018082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082P06AtanDown ^ 2) 2 3 q11EdgeS004G018082P06AtanH3 q11EdgeS004G018082P06AtanH2 q11EdgeS004G018082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_01efd1cda497493f : q11EdgeS004G018082P06AtanH1 = N3.frac (2464787441258883355013402144346474904884862828411208647340952395134488151810134884125175290753959227) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G018082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P06AtanH1_exact : hsum (-q11EdgeS004G018082P06AtanDown ^ 2) 1 5 = q11EdgeS004G018082P06AtanH1 := by
  have hBridge1 : q11EdgeS004G018082P06AtanDown = N3.frac (-43152899711) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43152899711 : Int) * (-43152899711 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1862172753467623883521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082P06AtanDown * q11EdgeS004G018082P06AtanDown) = N3.frac (1862172753467623883521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P06AtanDown ^ 2) = (q11EdgeS004G018082P06AtanDown * q11EdgeS004G018082P06AtanDown) := pow_two q11EdgeS004G018082P06AtanDown
  have hBridge8 : (q11EdgeS004G018082P06AtanDown ^ 2) = N3.frac (1862172753467623883521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082P06AtanDown ^ 2)) = N3.frac (-1862172753467623883521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1862172753467623883521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082P06AtanH1 = N3.frac (2464787441258883355013402144346474904884862828411208647340952395134488151810134884125175290753959227) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_01efd1cda497493f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082P06AtanH2 = N3.frac (1223079451423940467202362167057178370452127321548279453942964847701779786693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_07e9866bd083c06f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1862172753467623883521 : Int) * (1223079451423940467202362167057178370452127321548279453942964847701779786693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2277585229767790152847926279357787481260894910725301947880661900175631466504951151345919657786053 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082P06AtanDown ^ 2)) * q11EdgeS004G018082P06AtanH2) = N3.frac (-2277585229767790152847926279357787481260894910725301947880661900175631466504951151345919657786053) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2277585229767790152847926279357787481260894910725301947880661900175631466504951151345919657786053 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464787441258883355013402144346474904884862828411208647340952395134488151810134884125175290753959227 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G018082P06AtanDown ^ 2)) * q11EdgeS004G018082P06AtanH2)) = N3.frac (2464787441258883355013402144346474904884862828411208647340952395134488151810134884125175290753959227) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464787441258883355013402144346474904884862828411208647340952395134488151810134884125175290753959227 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464787441258883355013402144346474904884862828411208647340952395134488151810134884125175290753959227 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G018082P06AtanDown ^ 2)) * q11EdgeS004G018082P06AtanH2)) = q11EdgeS004G018082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082P06AtanDown ^ 2) 1 4 q11EdgeS004G018082P06AtanH2 q11EdgeS004G018082P06AtanH1 q11EdgeS004G018082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a23aba3a4316cc2a : q11EdgeS004G018082P06AtanH0 = N3.frac (8942905967554936789079513479867791053137213906382460776286169337320059483192257002726616418367525260423864912216733833349573) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G018082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P06AtanH0_exact : hsum (-q11EdgeS004G018082P06AtanDown ^ 2) 0 6 = q11EdgeS004G018082P06AtanH0 := by
  have hBridge1 : q11EdgeS004G018082P06AtanDown = N3.frac (-43152899711) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43152899711 : Int) * (-43152899711 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1862172753467623883521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082P06AtanDown * q11EdgeS004G018082P06AtanDown) = N3.frac (1862172753467623883521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P06AtanDown ^ 2) = (q11EdgeS004G018082P06AtanDown * q11EdgeS004G018082P06AtanDown) := pow_two q11EdgeS004G018082P06AtanDown
  have hBridge8 : (q11EdgeS004G018082P06AtanDown ^ 2) = N3.frac (1862172753467623883521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082P06AtanDown ^ 2)) = N3.frac (-1862172753467623883521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1862172753467623883521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082P06AtanH0 = N3.frac (8942905967554936789079513479867791053137213906382460776286169337320059483192257002726616418367525260423864912216733833349573) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a23aba3a4316cc2a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082P06AtanH1 = N3.frac (2464787441258883355013402144346474904884862828411208647340952395134488151810134884125175290753959227) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_01efd1cda497493f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1862172753467623883521 : Int) * (2464787441258883355013402144346474904884862828411208647340952395134488151810134884125175290753959227 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-4589860016201474078246451122645091415216665770798695672065333093284527096097736665104730748152325501539578668836231198267 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082P06AtanDown ^ 2)) * q11EdgeS004G018082P06AtanH1) = N3.frac (-4589860016201474078246451122645091415216665770798695672065333093284527096097736665104730748152325501539578668836231198267) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-4589860016201474078246451122645091415216665770798695672065333093284527096097736665104730748152325501539578668836231198267 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8942905967554936789079513479867791053137213906382460776286169337320059483192257002726616418367525260423864912216733833349573 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G018082P06AtanDown ^ 2)) * q11EdgeS004G018082P06AtanH1)) = N3.frac (8942905967554936789079513479867791053137213906382460776286169337320059483192257002726616418367525260423864912216733833349573) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8942905967554936789079513479867791053137213906382460776286169337320059483192257002726616418367525260423864912216733833349573 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8942905967554936789079513479867791053137213906382460776286169337320059483192257002726616418367525260423864912216733833349573 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G018082P06AtanDown ^ 2)) * q11EdgeS004G018082P06AtanH1)) = q11EdgeS004G018082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082P06AtanDown ^ 2) 0 5 q11EdgeS004G018082P06AtanH1 q11EdgeS004G018082P06AtanH0 q11EdgeS004G018082P06AtanH1_exact hBridge33
theorem q11EdgeS004G018082P06AtanP0_exact : (q11EdgeS004G018082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G018082P06AtanP0 := by
  have hBridge1 : q11EdgeS004G018082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G018082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_41963a5344c2a0bc : q11EdgeS004G018082P06AtanP1 = N3.frac (1862172753467623883521) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G018082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P06AtanP1_exact : (q11EdgeS004G018082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G018082P06AtanP1 := by
  have hBridge1 : q11EdgeS004G018082P06AtanP1 = N3.frac (1862172753467623883521) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_41963a5344c2a0bc
  have hBridge2 : q11EdgeS004G018082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G018082P06AtanDown = N3.frac (-43152899711) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43152899711 : Int) * (-43152899711 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1862172753467623883521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082P06AtanDown * q11EdgeS004G018082P06AtanDown) = N3.frac (1862172753467623883521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P06AtanDown ^ 2) = (q11EdgeS004G018082P06AtanDown * q11EdgeS004G018082P06AtanDown) := pow_two q11EdgeS004G018082P06AtanDown
  have hBridge10 : (q11EdgeS004G018082P06AtanDown ^ 2) = N3.frac (1862172753467623883521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1862172753467623883521 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1862172753467623883521 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P06AtanP0 * (q11EdgeS004G018082P06AtanDown ^ 2)) = N3.frac (1862172753467623883521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1862172753467623883521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1862172753467623883521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082P06AtanP0 * (q11EdgeS004G018082P06AtanDown ^ 2)) = q11EdgeS004G018082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P06AtanDown ^ 2) 0 q11EdgeS004G018082P06AtanP0 q11EdgeS004G018082P06AtanP1 q11EdgeS004G018082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5fc823d0b51d3d86 : q11EdgeS004G018082P06AtanP2 = N3.frac (3467687363757191918308375903065261775357441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G018082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P06AtanP2_exact : (q11EdgeS004G018082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G018082P06AtanP2 := by
  have hBridge1 : q11EdgeS004G018082P06AtanP2 = N3.frac (3467687363757191918308375903065261775357441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5fc823d0b51d3d86
  have hBridge2 : q11EdgeS004G018082P06AtanP1 = N3.frac (1862172753467623883521) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_41963a5344c2a0bc
  have hBridge3 : q11EdgeS004G018082P06AtanDown = N3.frac (-43152899711) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43152899711 : Int) * (-43152899711 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1862172753467623883521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082P06AtanDown * q11EdgeS004G018082P06AtanDown) = N3.frac (1862172753467623883521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P06AtanDown ^ 2) = (q11EdgeS004G018082P06AtanDown * q11EdgeS004G018082P06AtanDown) := pow_two q11EdgeS004G018082P06AtanDown
  have hBridge10 : (q11EdgeS004G018082P06AtanDown ^ 2) = N3.frac (1862172753467623883521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1862172753467623883521 : Int) * (1862172753467623883521 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3467687363757191918308375903065261775357441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P06AtanP1 * (q11EdgeS004G018082P06AtanDown ^ 2)) = N3.frac (3467687363757191918308375903065261775357441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3467687363757191918308375903065261775357441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3467687363757191918308375903065261775357441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082P06AtanP1 * (q11EdgeS004G018082P06AtanDown ^ 2)) = q11EdgeS004G018082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P06AtanDown ^ 2) 1 q11EdgeS004G018082P06AtanP1 q11EdgeS004G018082P06AtanP2 q11EdgeS004G018082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b7ae5af4c7485fad : q11EdgeS004G018082P06AtanP3 = N3.frac (6457432926332615929942496128902978179536706625306194658324629761) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G018082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P06AtanP3_exact : (q11EdgeS004G018082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G018082P06AtanP3 := by
  have hBridge1 : q11EdgeS004G018082P06AtanP3 = N3.frac (6457432926332615929942496128902978179536706625306194658324629761) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b7ae5af4c7485fad
  have hBridge2 : q11EdgeS004G018082P06AtanP2 = N3.frac (3467687363757191918308375903065261775357441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5fc823d0b51d3d86
  have hBridge3 : q11EdgeS004G018082P06AtanDown = N3.frac (-43152899711) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43152899711 : Int) * (-43152899711 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1862172753467623883521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082P06AtanDown * q11EdgeS004G018082P06AtanDown) = N3.frac (1862172753467623883521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P06AtanDown ^ 2) = (q11EdgeS004G018082P06AtanDown * q11EdgeS004G018082P06AtanDown) := pow_two q11EdgeS004G018082P06AtanDown
  have hBridge10 : (q11EdgeS004G018082P06AtanDown ^ 2) = N3.frac (1862172753467623883521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3467687363757191918308375903065261775357441 : Int) * (1862172753467623883521 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (6457432926332615929942496128902978179536706625306194658324629761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P06AtanP2 * (q11EdgeS004G018082P06AtanDown ^ 2)) = N3.frac (6457432926332615929942496128902978179536706625306194658324629761) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6457432926332615929942496128902978179536706625306194658324629761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (6457432926332615929942496128902978179536706625306194658324629761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082P06AtanP2 * (q11EdgeS004G018082P06AtanDown ^ 2)) = q11EdgeS004G018082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P06AtanDown ^ 2) 2 q11EdgeS004G018082P06AtanP2 q11EdgeS004G018082P06AtanP3 q11EdgeS004G018082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6e003140d5becec1 : q11EdgeS004G018082P06AtanP4 = N3.frac (12024855652761303462540706513377760652496916910737453499542403131611251093363314068481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G018082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P06AtanP4_exact : (q11EdgeS004G018082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G018082P06AtanP4 := by
  have hBridge1 : q11EdgeS004G018082P06AtanP4 = N3.frac (12024855652761303462540706513377760652496916910737453499542403131611251093363314068481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6e003140d5becec1
  have hBridge2 : q11EdgeS004G018082P06AtanP3 = N3.frac (6457432926332615929942496128902978179536706625306194658324629761) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b7ae5af4c7485fad
  have hBridge3 : q11EdgeS004G018082P06AtanDown = N3.frac (-43152899711) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43152899711 : Int) * (-43152899711 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1862172753467623883521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082P06AtanDown * q11EdgeS004G018082P06AtanDown) = N3.frac (1862172753467623883521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P06AtanDown ^ 2) = (q11EdgeS004G018082P06AtanDown * q11EdgeS004G018082P06AtanDown) := pow_two q11EdgeS004G018082P06AtanDown
  have hBridge10 : (q11EdgeS004G018082P06AtanDown ^ 2) = N3.frac (1862172753467623883521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6457432926332615929942496128902978179536706625306194658324629761 : Int) * (1862172753467623883521 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (12024855652761303462540706513377760652496916910737453499542403131611251093363314068481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P06AtanP3 * (q11EdgeS004G018082P06AtanDown ^ 2)) = N3.frac (12024855652761303462540706513377760652496916910737453499542403131611251093363314068481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12024855652761303462540706513377760652496916910737453499542403131611251093363314068481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (12024855652761303462540706513377760652496916910737453499542403131611251093363314068481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082P06AtanP3 * (q11EdgeS004G018082P06AtanDown ^ 2)) = q11EdgeS004G018082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P06AtanDown ^ 2) 3 q11EdgeS004G018082P06AtanP3 q11EdgeS004G018082P06AtanP4 q11EdgeS004G018082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f868379c0a97da5d : q11EdgeS004G018082P06AtanP5 = N3.frac (22392358560953238219831550014964965212568068063315254274730667189310515323119627902442904572286899761401601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G018082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P06AtanP5_exact : (q11EdgeS004G018082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G018082P06AtanP5 := by
  have hBridge1 : q11EdgeS004G018082P06AtanP5 = N3.frac (22392358560953238219831550014964965212568068063315254274730667189310515323119627902442904572286899761401601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f868379c0a97da5d
  have hBridge2 : q11EdgeS004G018082P06AtanP4 = N3.frac (12024855652761303462540706513377760652496916910737453499542403131611251093363314068481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6e003140d5becec1
  have hBridge3 : q11EdgeS004G018082P06AtanDown = N3.frac (-43152899711) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43152899711 : Int) * (-43152899711 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1862172753467623883521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082P06AtanDown * q11EdgeS004G018082P06AtanDown) = N3.frac (1862172753467623883521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P06AtanDown ^ 2) = (q11EdgeS004G018082P06AtanDown * q11EdgeS004G018082P06AtanDown) := pow_two q11EdgeS004G018082P06AtanDown
  have hBridge10 : (q11EdgeS004G018082P06AtanDown ^ 2) = N3.frac (1862172753467623883521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12024855652761303462540706513377760652496916910737453499542403131611251093363314068481 : Int) * (1862172753467623883521 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (22392358560953238219831550014964965212568068063315254274730667189310515323119627902442904572286899761401601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P06AtanP4 * (q11EdgeS004G018082P06AtanDown ^ 2)) = N3.frac (22392358560953238219831550014964965212568068063315254274730667189310515323119627902442904572286899761401601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22392358560953238219831550014964965212568068063315254274730667189310515323119627902442904572286899761401601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (22392358560953238219831550014964965212568068063315254274730667189310515323119627902442904572286899761401601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082P06AtanP4 * (q11EdgeS004G018082P06AtanDown ^ 2)) = q11EdgeS004G018082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P06AtanDown ^ 2) 4 q11EdgeS004G018082P06AtanP4 q11EdgeS004G018082P06AtanP5 q11EdgeS004G018082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b978f8cdcfffd8be : q11EdgeS004G018082P06AtanP6 = N3.frac (41698439998084611591556200935662774604875972204812892624993957371514285338483118913186697589292605993588270011397417957726917121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G018082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P06AtanP6_exact : (q11EdgeS004G018082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G018082P06AtanP6 := by
  have hBridge1 : q11EdgeS004G018082P06AtanP6 = N3.frac (41698439998084611591556200935662774604875972204812892624993957371514285338483118913186697589292605993588270011397417957726917121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b978f8cdcfffd8be
  have hBridge2 : q11EdgeS004G018082P06AtanP5 = N3.frac (22392358560953238219831550014964965212568068063315254274730667189310515323119627902442904572286899761401601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f868379c0a97da5d
  have hBridge3 : q11EdgeS004G018082P06AtanDown = N3.frac (-43152899711) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43152899711 : Int) * (-43152899711 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1862172753467623883521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082P06AtanDown * q11EdgeS004G018082P06AtanDown) = N3.frac (1862172753467623883521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P06AtanDown ^ 2) = (q11EdgeS004G018082P06AtanDown * q11EdgeS004G018082P06AtanDown) := pow_two q11EdgeS004G018082P06AtanDown
  have hBridge10 : (q11EdgeS004G018082P06AtanDown ^ 2) = N3.frac (1862172753467623883521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22392358560953238219831550014964965212568068063315254274730667189310515323119627902442904572286899761401601 : Int) * (1862172753467623883521 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (41698439998084611591556200935662774604875972204812892624993957371514285338483118913186697589292605993588270011397417957726917121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P06AtanP5 * (q11EdgeS004G018082P06AtanDown ^ 2)) = N3.frac (41698439998084611591556200935662774604875972204812892624993957371514285338483118913186697589292605993588270011397417957726917121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (41698439998084611591556200935662774604875972204812892624993957371514285338483118913186697589292605993588270011397417957726917121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (41698439998084611591556200935662774604875972204812892624993957371514285338483118913186697589292605993588270011397417957726917121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082P06AtanP5 * (q11EdgeS004G018082P06AtanDown ^ 2)) = q11EdgeS004G018082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P06AtanDown ^ 2) 5 q11EdgeS004G018082P06AtanP5 q11EdgeS004G018082P06AtanP6 q11EdgeS004G018082P06AtanP5_exact hBridge19
def q11EdgeS004G018082P06AtanSeries : QI := ⟨((-6065011849071604566385825434825514887760387527677364000584777039859242610838352391380044213966279234856341028829498551667468170880595712588284608413978260767479 : Rat) / (45045 * 2 ^ 520)), ((-6065011848930985390466939971319431647151861415994955271675774786943745738316429404577529566339239991506122198912701141000300184495466542151420229711643985214729 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G018082P06AtanShifted : QI := ⟨((8910011519895816494331323784527510328646386084156867923043296101228302644661920466966772502650624228400103421973155366069422403392570083773341764418358443100701972020898919609 : Rat) / (4295825958251953125 * 2 ^ 520)), ((8910011519909226983992874103131633911287435085128635292089026034915796395101088423324921177040951009843141330472262252063536720576869914978901061853838360022605458134655732551 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G018082P06AtanPositive : QI := ⟨((14251361458551269945980094524733764545641997728803291265798756291756820759083613229283684770658936341643535495525590842346692494882862180428202710124776584120879461597490279609 : Rat) / (4295825958251953125 * 2 ^ 520)), ((14251361458564680435715369783304228983550418794721858236750285545926319436243918615479778618478787405748931854679107904720237657410424983333067103220811204807826539473878813511 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G018082P06AtanValue : QI := ⟨((265675659459 : Rat) / 274877906944), ((531351318919 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_a1ff447858912df5 : q11EdgeS004G018082P06AtanSeries.lo = N3.frac (-6065011849071604566385825434825514887760387527677364000584777039859242610838352391380044213966279234856341028829498551667468170880595712588284608413978260767479) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d91faed5c7315031 : q11EdgeS004G018082P06AtanSeries.hi = N3.frac (-6065011848930985390466939971319431647151861415994955271675774786943745738316429404577529566339239991506122198912701141000300184495466542151420229711643985214729) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P06AtanSeries_exact : atser q11EdgeS004G018082P06AtanRatio = q11EdgeS004G018082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G018082P06AtanRatio q11EdgeS004G018082P06AtanDown q11EdgeS004G018082P06AtanUp q11EdgeS004G018082P06AtanH0 q11EdgeS004G018082P06AtanP6 q11EdgeS004G018082P06AtanSeries
    q11EdgeS004G018082P06AtanDown_exact q11EdgeS004G018082P06AtanUp_exact q11EdgeS004G018082P06AtanH0_exact q11EdgeS004G018082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082P06AtanDown = N3.frac (-43152899711) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G018082P06AtanUp = N3.frac (-21576449855) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G018082P06AtanH0 = N3.frac (8942905967554936789079513479867791053137213906382460776286169337320059483192257002726616418367525260423864912216733833349573) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a23aba3a4316cc2a
  have hBridge7 : q11EdgeS004G018082P06AtanP6 = N3.frac (41698439998084611591556200935662774604875972204812892624993957371514285338483118913186697589292605993588270011397417957726917121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b978f8cdcfffd8be
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-43152899711 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43152899710 rfl
  have hBridge11 : q11EdgeS004G018082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-43152899711 : Int) * (8942905967554936789079513479867791053137213906382460776286169337320059483192257002726616418367525260423864912216733833349573 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-385912324342801607142092605201407404855133263624076872688468272449735856386749956570399131852179835902330199907900533806514710873673403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G018082P06AtanDown * q11EdgeS004G018082P06AtanH0) = N3.frac (-385912324342801607142092605201407404855133263624076872688468272449735856386749956570399131852179835902330199907900533806514710873673403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G018082P06AtanDown) = N3.frac (43152899711) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-43152899711) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (43152899711 : Int) * (41698439998084611591556200935662774604875972204812892624993957371514285338483118913186697589292605993588270011397417957726917121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1799408599342496276102812833396820075840210480147914306966175774433965123415399719327232876490029293875152124827821604094140092047721852031 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G018082P06AtanDown) * q11EdgeS004G018082P06AtanP6) = N3.frac (1799408599342496276102812833396820075840210480147914306966175774433965123415399719327232876490029293875152124827821604094140092047721852031) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1799408599342496276102812833396820075840210480147914306966175774433965123415399719327232876490029293875152124827821604094140092047721852031 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1799408599342496276102812833396820075840210480147914306966175774433965123415399719327232876490029293875152124827821604094140092047721852031 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G018082P06AtanDown) * q11EdgeS004G018082P06AtanP6) / (13 : Rat)) = N3.frac (1799408599342496276102812833396820075840210480147914306966175774433965123415399719327232876490029293875152124827821604094140092047721852031) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-385912324342801607142092605201407404855133263624076872688468272449735856386749956570399131852179835902330199907900533806514710873673403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1799408599342496276102812833396820075840210480147914306966175774433965123415399719327232876490029293875152124827821604094140092047721852031 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-6065011849071604566385825434825514887760387527677364000584777039859242610838352391380044213966279234856341028829498551667468170880595712588284608413978260767479 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G018082P06AtanDown * q11EdgeS004G018082P06AtanH0) - (((-q11EdgeS004G018082P06AtanDown) * q11EdgeS004G018082P06AtanP6) / (13 : Rat))) = N3.frac (-6065011849071604566385825434825514887760387527677364000584777039859242610838352391380044213966279234856341028829498551667468170880595712588284608413978260767479) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-385912324342801607142092605201407404855133263624076872688468272449735856386749956570399131852179835902330199907900533806514710873673403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1799408599342496276102812833396820075840210480147914306966175774433965123415399719327232876490029293875152124827821604094140092047721852031 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-6065011849071604553915923841382015694367894592237400875012118412434196463562754274552665908697559179918617194753595545112663945823791996215893770523265826192649 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G018082P06AtanDown * q11EdgeS004G018082P06AtanH0) + (((-q11EdgeS004G018082P06AtanDown) * q11EdgeS004G018082P06AtanP6) / (13 : Rat))) = N3.frac (-6065011849071604553915923841382015694367894592237400875012118412434196463562754274552665908697559179918617194753595545112663945823791996215893770523265826192649) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-21576449855 : Int) * 1099511627776 - (-43152899711 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G018082P06AtanUp - q11EdgeS004G018082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-6065011849071604553915923841382015694367894592237400875012118412434196463562754274552665908697559179918617194753595545112663945823791996215893770523265826192649 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-6065011848930985390466939971319431647151861415994955271675774786943745738316429404577529566339239991506122198912701141000300184495466542151420229711643985214729 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G018082P06AtanDown * q11EdgeS004G018082P06AtanH0) + (((-q11EdgeS004G018082P06AtanDown) * q11EdgeS004G018082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G018082P06AtanUp - q11EdgeS004G018082P06AtanDown)) = N3.frac (-6065011848930985390466939971319431647151861415994955271675774786943745738316429404577529566339239991506122198912701141000300184495466542151420229711643985214729) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G018082P06AtanSeries.lo = N3.frac (-6065011849071604566385825434825514887760387527677364000584777039859242610838352391380044213966279234856341028829498551667468170880595712588284608413978260767479) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a1ff447858912df5
  have hBridge53 : q11EdgeS004G018082P06AtanSeries.hi = N3.frac (-6065011848930985390466939971319431647151861415994955271675774786943745738316429404577529566339239991506122198912701141000300184495466542151420229711643985214729) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d91faed5c7315031
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-6065011849071604566385825434825514887760387527677364000584777039859242610838352391380044213966279234856341028829498551667468170880595712588284608413978260767479 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-6065011849071604566385825434825514887760387527677364000584777039859242610838352391380044213966279234856341028829498551667468170880595712588284608413978260767479 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G018082P06AtanDown * q11EdgeS004G018082P06AtanH0) - (((-q11EdgeS004G018082P06AtanDown) * q11EdgeS004G018082P06AtanP6) / (13 : Rat))) = q11EdgeS004G018082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-6065011848930985390466939971319431647151861415994955271675774786943745738316429404577529566339239991506122198912701141000300184495466542151420229711643985214729 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-6065011848930985390466939971319431647151861415994955271675774786943745738316429404577529566339239991506122198912701141000300184495466542151420229711643985214729 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G018082P06AtanDown * q11EdgeS004G018082P06AtanH0) + (((-q11EdgeS004G018082P06AtanDown) * q11EdgeS004G018082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G018082P06AtanUp - q11EdgeS004G018082P06AtanDown)) = q11EdgeS004G018082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_0f8559506178eacc : q11EdgeS004G018082P06AtanShifted.lo = N3.frac (8910011519895816494331323784527510328646386084156867923043296101228302644661920466966772502650624228400103421973155366069422403392570083773341764418358443100701972020898919609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_97e2e9d1d18440dc : q11EdgeS004G018082P06AtanShifted.hi = N3.frac (8910011519909226983992874103131633911287435085128635292089026034915796395101088423324921177040951009843141330472262252063536720576869914978901061853838360022605458134655732551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P06AtanShifted_exact : atanS q11EdgeS004G018082P06AtanReduced = q11EdgeS004G018082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G018082P06AtanReduced q11EdgeS004G018082P06AtanRatio q11EdgeS004G018082P06AtanIndex q11EdgeS004G018082P06AtanSeries q11EdgeS004G018082P06AtanShifted
    q11EdgeS004G018082P06AtanIndex_exact q11EdgeS004G018082P06AtanRatio_exact q11EdgeS004G018082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G018082P06AtanSeries.lo = N3.frac (-6065011849071604566385825434825514887760387527677364000584777039859242610838352391380044213966279234856341028829498551667468170880595712588284608413978260767479) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a1ff447858912df5
  have hBridge9 : q11EdgeS004G018082P06AtanSeries.hi = N3.frac (-6065011848930985390466939971319431647151861415994955271675774786943745738316429404577529566339239991506122198912701141000300184495466542151420229711643985214729) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d91faed5c7315031
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-6065011849071604566385825434825514887760387527677364000584777039859242610838352391380044213966279234856341028829498551667468170880595712588284608413978260767479 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (8910011519895816494331323784527510328646386084156867923043296101228302644661920466966772502650624228400103421973155366069422403392570083773341764418358443100701972020898919609 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G018082P06AtanSeries.lo) = N3.frac (8910011519895816494331323784527510328646386084156867923043296101228302644661920466966772502650624228400103421973155366069422403392570083773341764418358443100701972020898919609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-6065011848930985390466939971319431647151861415994955271675774786943745738316429404577529566339239991506122198912701141000300184495466542151420229711643985214729 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (8910011519909226983992874103131633911287435085128635292089026034915796395101088423324921177040951009843141330472262252063536720576869914978901061853838360022605458134655732551 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G018082P06AtanSeries.hi) = N3.frac (8910011519909226983992874103131633911287435085128635292089026034915796395101088423324921177040951009843141330472262252063536720576869914978901061853838360022605458134655732551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G018082P06AtanShifted.lo = N3.frac (8910011519895816494331323784527510328646386084156867923043296101228302644661920466966772502650624228400103421973155366069422403392570083773341764418358443100701972020898919609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f8559506178eacc
  have hBridge21 : q11EdgeS004G018082P06AtanShifted.hi = N3.frac (8910011519909226983992874103131633911287435085128635292089026034915796395101088423324921177040951009843141330472262252063536720576869914978901061853838360022605458134655732551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_97e2e9d1d18440dc
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (8910011519895816494331323784527510328646386084156867923043296101228302644661920466966772502650624228400103421973155366069422403392570083773341764418358443100701972020898919609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (8910011519895816494331323784527510328646386084156867923043296101228302644661920466966772502650624228400103421973155366069422403392570083773341764418358443100701972020898919609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G018082P06AtanSeries.lo) = q11EdgeS004G018082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (8910011519909226983992874103131633911287435085128635292089026034915796395101088423324921177040951009843141330472262252063536720576869914978901061853838360022605458134655732551 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (8910011519909226983992874103131633911287435085128635292089026034915796395101088423324921177040951009843141330472262252063536720576869914978901061853838360022605458134655732551 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G018082P06AtanSeries.hi) = q11EdgeS004G018082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G018082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_5e7a089e7a2be8a5 : q11EdgeS004G018082P06AtanPositive.lo = N3.frac (14251361458551269945980094524733764545641997728803291265798756291756820759083613229283684770658936341643535495525590842346692494882862180428202710124776584120879461597490279609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_03e325618d261dc1 : q11EdgeS004G018082P06AtanPositive.hi = N3.frac (14251361458564680435715369783304228983550418794721858236750285545926319436243918615479778618478787405748931854679107904720237657410424983333067103220811204807826539473878813511) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P06AtanPositive_exact : atanP q11EdgeS004G018082P06AtanMagnitude = q11EdgeS004G018082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G018082P06AtanMagnitude q11EdgeS004G018082P06AtanReduced q11EdgeS004G018082P06AtanShifted q11EdgeS004G018082P06AtanPositive
    q11EdgeS004G018082P06AtanReduced_exact q11EdgeS004G018082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082P06AtanMagnitude = N3.frac (1555593912926980750929) (1074027970775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1074027970775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1074027970774999999999 rfl
  have hInt7 : (1 : Int) * 1074027970775000000000 < (1555593912926980750929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 481565942151980750928 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G018082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G018082P06AtanShifted.lo = N3.frac (8910011519895816494331323784527510328646386084156867923043296101228302644661920466966772502650624228400103421973155366069422403392570083773341764418358443100701972020898919609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f8559506178eacc
  have hBridge24 : q11EdgeS004G018082P06AtanShifted.hi = N3.frac (8910011519909226983992874103131633911287435085128635292089026034915796395101088423324921177040951009843141330472262252063536720576869914978901061853838360022605458134655732551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_97e2e9d1d18440dc
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (8910011519909226983992874103131633911287435085128635292089026034915796395101088423324921177040951009843141330472262252063536720576869914978901061853838360022605458134655732551 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (14251361458551269945980094524733764545641997728803291265798756291756820759083613229283684770658936341643535495525590842346692494882862180428202710124776584120879461597490279609 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G018082P06AtanShifted.hi) = N3.frac (14251361458551269945980094524733764545641997728803291265798756291756820759083613229283684770658936341643535495525590842346692494882862180428202710124776584120879461597490279609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (8910011519895816494331323784527510328646386084156867923043296101228302644661920466966772502650624228400103421973155366069422403392570083773341764418358443100701972020898919609 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (14251361458564680435715369783304228983550418794721858236750285545926319436243918615479778618478787405748931854679107904720237657410424983333067103220811204807826539473878813511 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G018082P06AtanShifted.lo) = N3.frac (14251361458564680435715369783304228983550418794721858236750285545926319436243918615479778618478787405748931854679107904720237657410424983333067103220811204807826539473878813511) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G018082P06AtanPositive.lo = N3.frac (14251361458551269945980094524733764545641997728803291265798756291756820759083613229283684770658936341643535495525590842346692494882862180428202710124776584120879461597490279609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5e7a089e7a2be8a5
  have hBridge46 : q11EdgeS004G018082P06AtanPositive.hi = N3.frac (14251361458564680435715369783304228983550418794721858236750285545926319436243918615479778618478787405748931854679107904720237657410424983333067103220811204807826539473878813511) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_03e325618d261dc1
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (14251361458551269945980094524733764545641997728803291265798756291756820759083613229283684770658936341643535495525590842346692494882862180428202710124776584120879461597490279609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (14251361458551269945980094524733764545641997728803291265798756291756820759083613229283684770658936341643535495525590842346692494882862180428202710124776584120879461597490279609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G018082P06AtanShifted.hi) = q11EdgeS004G018082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (14251361458564680435715369783304228983550418794721858236750285545926319436243918615479778618478787405748931854679107904720237657410424983333067103220811204807826539473878813511 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (14251361458564680435715369783304228983550418794721858236750285545926319436243918615479778618478787405748931854679107904720237657410424983333067103220811204807826539473878813511 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G018082P06AtanShifted.lo) = q11EdgeS004G018082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G018082P06AtanValue_exact : atanI q11EdgeS004G018082P06AtanArgument = q11EdgeS004G018082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G018082P06AtanArgument q11EdgeS004G018082P06AtanMagnitude q11EdgeS004G018082P06AtanPositive q11EdgeS004G018082P06AtanValue
    q11EdgeS004G018082P06AtanMagnitude_exact q11EdgeS004G018082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082P06AtanArgument = N3.frac (1555593912926980750929) (1074027970775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1074027970775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1074027970774999999999 rfl
  have hInt7 : (0 : Int) * 1074027970775000000000 ≤ (1555593912926980750929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1555593912926980750929 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G018082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G018082P06AtanPositive.lo = N3.frac (14251361458551269945980094524733764545641997728803291265798756291756820759083613229283684770658936341643535495525590842346692494882862180428202710124776584120879461597490279609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5e7a089e7a2be8a5
  have hBridge10 : q11EdgeS004G018082P06AtanPositive.hi = N3.frac (14251361458564680435715369783304228983550418794721858236750285545926319436243918615479778618478787405748931854679107904720237657410424983333067103220811204807826539473878813511) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_03e325618d261dc1
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1062702637836 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (14251361458551269945980094524733764545641997728803291265798756291756820759083613229283684770658936341643535495525590842346692494882862180428202710124776584120879461597490279609 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9622783990043622059916958333623837288406060864508193774321601670700754236510861584921368092610296107193768477622743452818237230604623772057650555019122257743018649228970819584 rfl
  have hInt13 : (14251361458551269945980094524733764545641997728803291265798756291756820759083613229283684770658936341643535495525590842346692494882862180428202710124776584120879461597490279609 : Int) * 1099511627776 < ((1062702637836 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5122204003224548993557454655736083092753803231892791569905884296888280449393994947550322038271739168692400591029850887042781901506316980951067797507221934256981350771029180415 rfl
  have hBridge14 : (rdn q11EdgeS004G018082P06AtanPositive.lo) = N3.frac (1062702637836) 1099511627776 := root129_rdn_cert (1062702637836 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1062702637838 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (14251361458564680435715369783304228983550418794721858236750285545926319436243918615479778618478787405748931854679107904720237657410424983333067103220811204807826539473878813511 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9622785394881289884673194265272843913378763660292846278482841237517808020333472401713350262138336909855062134696512923488273986490193140612294284848682977577612876039151681535 rfl
  have hInt17 : (14251361458564680435715369783304228983550418794721858236750285545926319436243918615479778618478787405748931854679107904720237657410424983333067103220811204807826539473878813511 : Int) * 1099511627776 ≤ (1062702637838 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5122202598386881168801218724087076467781100436108139065744644730071226665571384130758339868743698366031106933956081416372745145620747612396424067677661214422387123960848318464 rfl
  have hBridge18 : (rup q11EdgeS004G018082P06AtanPositive.hi) = N3.frac (1062702637838) 1099511627776 := root129_rup_cert (1062702637838 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G018082P06AtanValue.lo = N3.frac (265675659459) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G018082P06AtanValue.hi = N3.frac (531351318919) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1062702637836 : Int) * 274877906944 = (265675659459 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G018082P06AtanPositive.lo) = q11EdgeS004G018082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1062702637838 : Int) * 549755813888 = (531351318919 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G018082P06AtanPositive.hi) = q11EdgeS004G018082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G018082P06 : EV := ⟨⟨((-60908368867 : Rat) / 1099511627776), ((-1903386527 : Rat) / 34359738368)⟩, ⟨((619914286577 : Rat) / 2199023255552), ((619914286579 : Rat) / 2199023255552)⟩, ⟨((265675659459 : Rat) / 274877906944), ((531351318919 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G018082P06AtU_exact : edge q11EdgeS004G018082P06U q11EdgeS004G018082Y = q11EdgeS004G018082P06 := by
  refine q11Edge082_exact q11EdgeS004G018082P06U q11EdgeS004G018082Y q11EdgeS004G018082P06LogArgument q11EdgeS004G018082P06AtanArgument q11EdgeS004G018082P06LogValue q11EdgeS004G018082P06AtanValue q11EdgeS004G018082P06
    q11EdgeS004G018082P06LogArgument_exact q11EdgeS004G018082P06AtanArgument_exact q11EdgeS004G018082P06LogValue_exact q11EdgeS004G018082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082P06U = N3.frac (1555593912926980750929) (1425974688813266605000) := rfl
  have hBridge5 : q11EdgeS004G018082Y = N3.frac (214805594155000000) (285194937762653321) := rfl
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
  have hInt17 : 0 < (1425974688813266605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1425974688813266604999 rfl
  have hInt18 : (0 : Int) * 1425974688813266605000 ≤ (1555593912926980750929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1555593912926980750929 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G018082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (285194937762653321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 285194937762653320 rfl
  have hInt22 : (0 : Int) * 285194937762653321 ≤ (214805594155000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 214805594155000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G018082P06LogValue.lo = N3.frac (619914286577) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G018082P06LogValue.hi = N3.frac (619914286579) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (619914286577 : Int) * (2199023255552 : Int) = (619914286577 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P06LogValue.lo) = N3.frac (619914286577) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (619914286579 : Int) * (2199023255552 : Int) = (619914286579 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P06LogValue.hi) = N3.frac (619914286579) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G018082P06AtanValue.lo = N3.frac (265675659459) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G018082P06AtanValue.hi = N3.frac (531351318919) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((619914286577 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1579108968975 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1579108968975) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (125430060101155985805392897638400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1555593912926980750929 : Int) * (-1579108968975 : Int) * (125430060101155985805392897638400 : Int) = (-98258091999436419922366578537111 : Int) * 1425974688813266605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G018082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P06LogValue.lo) - (1 : Rat))) = N3.frac (-98258091999436419922366578537111) (125430060101155985805392897638400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1224902930675351423880790016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (214805594155000000 : Int) * (265675659459 : Int) * (1224902930675351423880790016 : Int) = (891697154415811575971015625 : Int) * 285194937762653321 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G018082Y * q11EdgeS004G018082P06AtanValue.lo) = N3.frac (891697154415811575971015625) (1224902930675351423880790016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (125430060101155985805392897638400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1224902930675351423880790016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (125430060101155985805392897638400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-98258091999436419922366578537111 : Int) * 1224902930675351423880790016 + (891697154415811575971015625 : Int) * 125430060101155985805392897638400) * (125430060101155985805392897638400 : Int) = (-6948303387257314542934578537111 : Int) * 125430060101155985805392897638400 * 1224902930675351423880790016 := rfl
  have hBridge57 : ((q11EdgeS004G018082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082P06AtanValue.lo)) = N3.frac (-6948303387257314542934578537111) (125430060101155985805392897638400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((619914286579 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1579108968973 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1579108968973) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3135751502528899645134822440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1555593912926980750929 : Int) * (-1579108968973 : Int) * (3135751502528899645134822440960000 : Int) = (-2456452299982799310233310501925917 : Int) * 1425974688813266605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G018082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P06LogValue.hi) - (1 : Rat))) = N3.frac (-2456452299982799310233310501925917) (3135751502528899645134822440960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2449805861350702847761580032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (214805594155000000 : Int) * (531351318919 : Int) * (2449805861350702847761580032 : Int) = (1783394308834979489350703125 : Int) * 285194937762653321 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G018082Y * q11EdgeS004G018082P06AtanValue.hi) = N3.frac (1783394308834979489350703125) (2449805861350702847761580032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3135751502528899645134822440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2449805861350702847761580032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3135751502528899645134822440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2456452299982799310233310501925917 : Int) * 2449805861350702847761580032 + (1783394308834979489350703125 : Int) * 3135751502528899645134822440960000) * (3135751502528899645134822440960000 : Int) = (-173707584674025563864410501925917 : Int) * 3135751502528899645134822440960000 * 2449805861350702847761580032 := rfl
  have hBridge77 : ((q11EdgeS004G018082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082P06AtanValue.hi)) = N3.frac (-173707584674025563864410501925917) (3135751502528899645134822440960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (125430060101155985805392897638400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-60908368867 : Int) * 125430060101155985805392897638400 ≤ (-6948303387257314542934578537111 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46403707275450800006211949297664 rfl
  have hInt80 : (-6948303387257314542934578537111 : Int) * 1099511627776 < ((-60908368867 : Int)+1) * 125430060101155985805392897638400 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79026352825705185799180948340735 rfl
  have hBridge81 : (rdn ((q11EdgeS004G018082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082P06AtanValue.lo))) = N3.frac (-60908368867) 1099511627776 := root129_rdn_cert (-60908368867 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3135751502528899645134822440960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-60908368864 : Int)-1) * 3135751502528899645134822440960000 < (-173707584674025563864410501925917 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3033001837245131963037181078929407 rfl
  have hInt84 : (-173707584674025563864410501925917 : Int) * 1099511627776 ≤ (-60908368864 : Int) * 3135751502528899645134822440960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102749665283767682097641362030592 rfl
  have hBridge85 : (rup ((q11EdgeS004G018082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082P06AtanValue.hi))) = N3.frac (-60908368864) 1099511627776 := root129_rup_cert (-60908368864 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G018082P06.g.lo = N3.frac (-60908368867) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-60908368867 : Int) * 1099511627776 = (-60908368867 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G018082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082P06AtanValue.lo))) = q11EdgeS004G018082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G018082P06.g.hi = N3.frac (-1903386527) (34359738368) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-60908368864 : Int) * 34359738368 = (-1903386527 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G018082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082P06AtanValue.hi))) = q11EdgeS004G018082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G018082P06.l.lo = N3.frac (619914286577) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (619914286577 : Int) * 2199023255552 = (619914286577 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P06LogValue.lo) = q11EdgeS004G018082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G018082P06.l.hi = N3.frac (619914286579) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (619914286579 : Int) * 2199023255552 = (619914286579 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P06LogValue.hi) = q11EdgeS004G018082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G018082P06.a.lo = N3.frac (265675659459) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (265675659459 : Int) * 274877906944 = (265675659459 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G018082P06AtanValue.lo = q11EdgeS004G018082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G018082P06.a.hi = N3.frac (531351318919) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (531351318919 : Int) * 549755813888 = (531351318919 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G018082P06AtanValue.hi = q11EdgeS004G018082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G018082P06_exact : edge (q11EdgeS004G018082X - pinnedEdge 6) q11EdgeS004G018082Y = q11EdgeS004G018082P06 := by
  rw [q11EdgeS004G018082P06U_exact]
  exact q11EdgeS004G018082P06AtU_exact

end Li2Lean.P0.Q11Data
end
