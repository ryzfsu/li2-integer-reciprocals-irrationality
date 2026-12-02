/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G001.Coordinates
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
def q11EdgeS000G001082F00U : Rat := ((3633000578751986326701 : Rat) / 1250001654522545245000)
def q11EdgeS000G001082F00LogArgument : Rat := ((13198704050814367002801768101901263105543401 : Rat) / 1562504136309100557352723993072110025000000)
def q11EdgeS000G001082F00AtanArgument : Rat := ((3633000578751986326701 : Rat) / 3293266175000000000)
theorem q11EdgeS000G001082F00U_exact : q11EdgeS000G001082X + frequencyEdge 0 = q11EdgeS000G001082F00U := by
  have hBridge1 : q11EdgeS000G001082X = N3.frac (3007999751490713704201) (1250001654522545245000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007999751490713704201 : Int) * 2 + (1 : Int) * 1250001654522545245000) * (1250001654522545245000 : Int) = (3633000578751986326701 : Int) * 1250001654522545245000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G001082X + frequencyEdge 0) = N3.frac (3633000578751986326701) (1250001654522545245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G001082F00U = N3.frac (3633000578751986326701) (1250001654522545245000) := rfl
  have hInt9 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3633000578751986326701 : Int) * 1250001654522545245000 = (3633000578751986326701 : Int) * 1250001654522545245000 := rfl
  have hBridge12 : (q11EdgeS000G001082X + frequencyEdge 0) = q11EdgeS000G001082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G001082F00LogArgument_exact : q11EdgeS000G001082F00U ^ 2 + q11EdgeS000G001082Y ^ 2 = q11EdgeS000G001082F00LogArgument := by
  have hBridge1 : q11EdgeS000G001082F00U = N3.frac (3633000578751986326701) (1250001654522545245000) := rfl
  have hInt2 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3633000578751986326701 : Int) * (3633000578751986326701 : Int) * (1562504136309100557352723993072110025000000 : Int) = (13198693205212267603671143101901263105543401 : Int) * 1250001654522545245000 * 1250001654522545245000 := rfl
  have hBridge6 : (q11EdgeS000G001082F00U * q11EdgeS000G001082F00U) = N3.frac (13198693205212267603671143101901263105543401) (1562504136309100557352723993072110025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F00U ^ 2) = (q11EdgeS000G001082F00U * q11EdgeS000G001082F00U) := pow_two q11EdgeS000G001082F00U
  have hBridge8 : (q11EdgeS000G001082F00U ^ 2) = N3.frac (13198693205212267603671143101901263105543401) (1562504136309100557352723993072110025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082Y = N3.frac (658653235000000) (250000330904509049) := rfl
  have hInt10 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62500165452364022294108959722884401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (658653235000000 : Int) * (658653235000000 : Int) * (62500165452364022294108959722884401 : Int) = (433824083975965225000000000000 : Int) * 250000330904509049 * 250000330904509049 := rfl
  have hBridge14 : (q11EdgeS000G001082Y * q11EdgeS000G001082Y) = N3.frac (433824083975965225000000000000) (62500165452364022294108959722884401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G001082Y ^ 2) = (q11EdgeS000G001082Y * q11EdgeS000G001082Y) := pow_two q11EdgeS000G001082Y
  have hBridge16 : (q11EdgeS000G001082Y ^ 2) = N3.frac (433824083975965225000000000000) (62500165452364022294108959722884401) := hBridge15.trans hBridge14
  have hInt17 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62500165452364022294108959722884401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((13198693205212267603671143101901263105543401 : Int) * 62500165452364022294108959722884401 + (433824083975965225000000000000 : Int) * 1562504136309100557352723993072110025000000) * (1562504136309100557352723993072110025000000 : Int) = (13198704050814367002801768101901263105543401 : Int) * 1562504136309100557352723993072110025000000 * 62500165452364022294108959722884401 := rfl
  have hBridge21 : ((q11EdgeS000G001082F00U ^ 2) + (q11EdgeS000G001082Y ^ 2)) = N3.frac (13198704050814367002801768101901263105543401) (1562504136309100557352723993072110025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G001082F00LogArgument = N3.frac (13198704050814367002801768101901263105543401) (1562504136309100557352723993072110025000000) := rfl
  have hInt23 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13198704050814367002801768101901263105543401 : Int) * 1562504136309100557352723993072110025000000 = (13198704050814367002801768101901263105543401 : Int) * 1562504136309100557352723993072110025000000 := rfl
  have hBridge26 : ((q11EdgeS000G001082F00U ^ 2) + (q11EdgeS000G001082Y ^ 2)) = q11EdgeS000G001082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G001082F00AtanArgument_exact : q11EdgeS000G001082F00U / q11EdgeS000G001082Y = q11EdgeS000G001082F00AtanArgument := by
  have hBridge1 : q11EdgeS000G001082F00U = N3.frac (3633000578751986326701) (1250001654522545245000) := rfl
  have hBridge2 : q11EdgeS000G001082Y = N3.frac (658653235000000) (250000330904509049) := rfl
  have hInt3 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (658653235000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3633000578751986326701 : Int) * 250000330904509049 * (3293266175000000000 : Int) = (3633000578751986326701 : Int) * 1250001654522545245000 * (658653235000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G001082F00U / q11EdgeS000G001082Y) = N3.frac (3633000578751986326701) (3293266175000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G001082F00AtanArgument = N3.frac (3633000578751986326701) (3293266175000000000) := rfl
  have hInt10 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3633000578751986326701 : Int) * 3293266175000000000 = (3633000578751986326701 : Int) * 3293266175000000000 := rfl
  have hBridge13 : (q11EdgeS000G001082F00U / q11EdgeS000G001082Y) = q11EdgeS000G001082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G001082F00LogK : Int := 3
def q11EdgeS000G001082F00LogDown : Rat := ((1160967212679 : Rat) / 1099511627776)
def q11EdgeS000G001082F00LogUp : Rat := ((145120901585 : Rat) / 137438953472)
def q11EdgeS000G001082F00LogY : Rat := ((61455584903 : Rat) / 2260478840455)
theorem q11EdgeS000G001082F00LogK_exact : logRed q11EdgeS000G001082F00LogArgument = q11EdgeS000G001082F00LogK := by
  have hBridge1 : q11EdgeS000G001082F00LogArgument = N3.frac (13198704050814367002801768101901263105543401) (1562504136309100557352723993072110025000000) := rfl
  have hInt2 : (1562504136309100557352723993072110025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (723268976954581317761086136970772624016601 : Int) * 13198704050814367002801768101901263105543401 + (-6109560259154620895342603971682740353053174 : Int) * 1562504136309100557352723993072110025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G001082F00LogArgument.num = (13198704050814367002801768101901263105543401 : Int) ∧ q11EdgeS000G001082F00LogArgument.den = (1562504136309100557352723993072110025000000 : Nat) := N3.canonical hInt2 (723268976954581317761086136970772624016601) (-6109560259154620895342603971682740353053174) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 13198704050814367002801768101901263105543401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (13198704050814367002801768101901263105543401 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 13198704050814367002801768101901263105543401 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1562504136309100557352723993072110025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1562504136309100557352723993072110025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1562504136309100557352723993072110025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12500033090472804458821791944576880200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13198704050814367002801768101901263105543401 : Int) * 1 * (12500033090472804458821791944576880200000000 : Int) = (13198704050814367002801768101901263105543401 : Int) * 1562504136309100557352723993072110025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS000G001082F00LogArgument / pow2z (3 : Int)) = N3.frac (13198704050814367002801768101901263105543401) (12500033090472804458821791944576880200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12500033090472804458821791944576880200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12500033090472804458821791944576880199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (13198704050814367002801768101901263105543401 : Int) * 3 ≤ (4 : Int) * 12500033090472804458821791944576880200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10404020209448116826881863472603731483369797 rfl
  have hBridge42 : (q11EdgeS000G001082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12500033090472804458821791944576880200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12500033090472804458821791944576880199999999 rfl
  have hInt45 : (2 : Int) * 12500033090472804458821791944576880200000000 ≤ (13198704050814367002801768101901263105543401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14596045971497492090761720416550028916630203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G001082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 140 = 3 := rfl
  have he : (Nat.log2 q11EdgeS000G001082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G001082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 13198704050814367002801768101901263105543401 : Int) - (Nat.log2 1562504136309100557352723993072110025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G001082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS000G001082F00LogDown_exact : rdn (q11EdgeS000G001082F00LogArgument / pow2z q11EdgeS000G001082F00LogK) = q11EdgeS000G001082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G001082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G001082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G001082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082F00LogArgument = N3.frac (13198704050814367002801768101901263105543401) (1562504136309100557352723993072110025000000) := rfl
  have hInt10 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12500033090472804458821791944576880200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13198704050814367002801768101901263105543401 : Int) * 1 * (12500033090472804458821791944576880200000000 : Int) = (13198704050814367002801768101901263105543401 : Int) * 1562504136309100557352723993072110025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082F00LogArgument / pow2z q11EdgeS000G001082F00LogK) = N3.frac (13198704050814367002801768101901263105543401) (12500033090472804458821791944576880200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12500033090472804458821791944576880200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1160967212679 : Int) * 12500033090472804458821791944576880200000000 ≤ (13198704050814367002801768101901263105543401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3111658847095572092855781786773666725106176 rfl
  have hInt18 : (13198704050814367002801768101901263105543401 : Int) * 1099511627776 < ((1160967212679 : Int)+1) * 12500033090472804458821791944576880200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9388374243377232365966010157803213474893823 rfl
  have hBridge19 : (rdn (q11EdgeS000G001082F00LogArgument / pow2z q11EdgeS000G001082F00LogK)) = N3.frac (1160967212679) 1099511627776 := root129_rdn_cert (1160967212679 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G001082F00LogDown = N3.frac (1160967212679) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160967212679 : Int) * 1099511627776 = (1160967212679 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G001082F00LogArgument / pow2z q11EdgeS000G001082F00LogK)) = q11EdgeS000G001082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G001082F00LogUp_exact : rup (q11EdgeS000G001082F00LogArgument / pow2z q11EdgeS000G001082F00LogK) = q11EdgeS000G001082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G001082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G001082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G001082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082F00LogArgument = N3.frac (13198704050814367002801768101901263105543401) (1562504136309100557352723993072110025000000) := rfl
  have hInt10 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12500033090472804458821791944576880200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13198704050814367002801768101901263105543401 : Int) * 1 * (12500033090472804458821791944576880200000000 : Int) = (13198704050814367002801768101901263105543401 : Int) * 1562504136309100557352723993072110025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082F00LogArgument / pow2z q11EdgeS000G001082F00LogK) = N3.frac (13198704050814367002801768101901263105543401) (12500033090472804458821791944576880200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12500033090472804458821791944576880200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1160967212680 : Int)-1) * 12500033090472804458821791944576880200000000 < (13198704050814367002801768101901263105543401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3111658847095572092855781786773666725106175 rfl
  have hInt18 : (13198704050814367002801768101901263105543401 : Int) * 1099511627776 ≤ (1160967212680 : Int) * 12500033090472804458821791944576880200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9388374243377232365966010157803213474893824 rfl
  have hBridge19 : (rup (q11EdgeS000G001082F00LogArgument / pow2z q11EdgeS000G001082F00LogK)) = N3.frac (1160967212680) 1099511627776 := root129_rup_cert (1160967212680 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G001082F00LogUp = N3.frac (145120901585) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160967212680 : Int) * 137438953472 = (145120901585 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G001082F00LogArgument / pow2z q11EdgeS000G001082F00LogK)) = q11EdgeS000G001082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G001082F00LogY_exact : logCoordinate q11EdgeS000G001082F00LogDown = q11EdgeS000G001082F00LogY := by
  have hBridge1 : q11EdgeS000G001082F00LogDown = N3.frac (1160967212679) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1160967212679 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (61455584903 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G001082F00LogDown - (1 : Rat)) = N3.frac (61455584903) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1160967212679 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2260478840455 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G001082F00LogDown + (1 : Rat)) = N3.frac (2260478840455) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2260478840455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2260478840455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (61455584903 : Int) * 1099511627776 * (2260478840455 : Int) = (61455584903 : Int) * 1099511627776 * (2260478840455 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G001082F00LogDown - (1 : Rat)) / (q11EdgeS000G001082F00LogDown + (1 : Rat))) = N3.frac (61455584903) (2260478840455) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G001082F00LogDown = ((q11EdgeS000G001082F00LogDown - (1 : Rat)) / (q11EdgeS000G001082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G001082F00LogDown = N3.frac (61455584903) (2260478840455) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G001082F00LogY = N3.frac (61455584903) (2260478840455) := rfl
  have hInt23 : (2260478840455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2260478840455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61455584903 : Int) * 2260478840455 = (61455584903 : Int) * 2260478840455 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G001082F00LogDown = q11EdgeS000G001082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G001082F00LogH0 : Rat := ((2414597409080627353196286407180113682437193921708067102877653331358104236313338624385899757349213679589582828627326456918830012 : Rat) / 2414002389960898397246552206776892716729291281735917960404285341074567790426197221016145204984769843893763446967746122001953125)
def q11EdgeS000G001082F00LogH1 : Rat := ((157546300044589668769086420644143460971030536308866611562652361992633147989138276805669823990986484743 : Rat) / 472429276988934240759267176714783445701186825762443067807440462086015071794456486381623498029708203125)
def q11EdgeS000G001082F00LogH2 : Rat := ((18501002616225290428415954381178778277506908810293779500743757843191579497952 : Rat) / 92456172655198711820777965441620561541211202047704213573755457715684506453125)
def q11EdgeS000G001082F00LogH3 : Rat := ((2586346603793976466163778466807022380900312023509903 : Rat) / 18094018043357075995125463968706679362046813789983125)
def q11EdgeS000G001082F00LogH4 : Rat := ((56241401569834523364351956 : Rat) / 505866694226333353116095475)
def q11EdgeS000G001082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G001082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G001082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G001082F00LogP1 : Rat := ((3776788915769841519409 : Rat) / 5109764588144781344607025)
def q11EdgeS000G001082F00LogP2 : Rat := ((14264134514281935059213993067475957723709281 : Rat) / 26109694146258406919372963879807618127051679350625)
def q11EdgeS000G001082F00LogP3 : Rat := ((53872625126590044503918440726716010968253529118017916908434934929 : Rat) / 133414390555842296999679603811862282166249930804767984954914080397813140625)
def q11EdgeS000G001082F00LogP4 : Rat := ((203465533441529135413761391828695076641187505705207601470509469069868174268957405536961 : Rat) / 681716128411160520576143112142544654691467281042486389332525919316039064638465348314031021687890625)
def q11EdgeS000G001082F00LogP5 : Rat := ((768446371443165254692217453580859324146697618831136820709721738145447033464355763097700894488191645748376049 : Rat) / 3483408932122508509735284569663625853866221185766115382978766725937327258912261502187799718592741477480178134152591806640625)
def q11EdgeS000G001082F00LogP6 : Rat := ((2902259738030101008610857743214249702723757070599311338595464194016194814339300271761494109995046515185481391086406927456464235041 : Rat) / 17799399607386822289782828209882591772107302399339027617686594942203672695353352995000162805408979717493241725757711820980638541920294853926025390625)
theorem q11EdgeS000G001082F00LogH6_exact : hsum (q11EdgeS000G001082F00LogY ^ 2) 6 0 = q11EdgeS000G001082F00LogH6 := by
  have hBridge1 : q11EdgeS000G001082F00LogY = N3.frac (61455584903) (2260478840455) := rfl
  have hInt2 : (2260478840455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260478840455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109764588144781344607025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61455584903 : Int) * (61455584903 : Int) * (5109764588144781344607025 : Int) = (3776788915769841519409 : Int) * 2260478840455 * 2260478840455 := rfl
  have hBridge6 : (q11EdgeS000G001082F00LogY * q11EdgeS000G001082F00LogY) = N3.frac (3776788915769841519409) (5109764588144781344607025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F00LogY ^ 2) = (q11EdgeS000G001082F00LogY * q11EdgeS000G001082F00LogY) := pow_two q11EdgeS000G001082F00LogY
  have hBridge8 : (q11EdgeS000G001082F00LogY ^ 2) = N3.frac (3776788915769841519409) (5109764588144781344607025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G001082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G001082F00LogH5_exact : hsum (q11EdgeS000G001082F00LogY ^ 2) 5 1 = q11EdgeS000G001082F00LogH5 := by
  have hBridge1 : q11EdgeS000G001082F00LogY = N3.frac (61455584903) (2260478840455) := rfl
  have hInt2 : (2260478840455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260478840455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109764588144781344607025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61455584903 : Int) * (61455584903 : Int) * (5109764588144781344607025 : Int) = (3776788915769841519409 : Int) * 2260478840455 * 2260478840455 := rfl
  have hBridge6 : (q11EdgeS000G001082F00LogY * q11EdgeS000G001082F00LogY) = N3.frac (3776788915769841519409) (5109764588144781344607025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F00LogY ^ 2) = (q11EdgeS000G001082F00LogY * q11EdgeS000G001082F00LogY) := pow_two q11EdgeS000G001082F00LogY
  have hBridge8 : (q11EdgeS000G001082F00LogY ^ 2) = N3.frac (3776788915769841519409) (5109764588144781344607025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5109764588144781344607025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3776788915769841519409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5109764588144781344607025 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G001082F00LogY ^ 2) * q11EdgeS000G001082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G001082F00LogY ^ 2) * q11EdgeS000G001082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G001082F00LogY ^ 2) * q11EdgeS000G001082F00LogH6)) = q11EdgeS000G001082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082F00LogY ^ 2) 5 0 q11EdgeS000G001082F00LogH6 q11EdgeS000G001082F00LogH5 q11EdgeS000G001082F00LogH6_exact hBridge32
theorem q11EdgeS000G001082F00LogH4_exact : hsum (q11EdgeS000G001082F00LogY ^ 2) 4 2 = q11EdgeS000G001082F00LogH4 := by
  have hBridge1 : q11EdgeS000G001082F00LogY = N3.frac (61455584903) (2260478840455) := rfl
  have hInt2 : (2260478840455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260478840455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109764588144781344607025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61455584903 : Int) * (61455584903 : Int) * (5109764588144781344607025 : Int) = (3776788915769841519409 : Int) * 2260478840455 * 2260478840455 := rfl
  have hBridge6 : (q11EdgeS000G001082F00LogY * q11EdgeS000G001082F00LogY) = N3.frac (3776788915769841519409) (5109764588144781344607025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F00LogY ^ 2) = (q11EdgeS000G001082F00LogY * q11EdgeS000G001082F00LogY) := pow_two q11EdgeS000G001082F00LogY
  have hBridge8 : (q11EdgeS000G001082F00LogY ^ 2) = N3.frac (3776788915769841519409) (5109764588144781344607025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082F00LogH4 = N3.frac (56241401569834523364351956) (505866694226333353116095475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5109764588144781344607025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56207410469592594790677275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3776788915769841519409 : Int) * (1 : Int) * (56207410469592594790677275 : Int) = (3776788915769841519409 : Int) * 5109764588144781344607025 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G001082F00LogY ^ 2) * q11EdgeS000G001082F00LogH5) = N3.frac (3776788915769841519409) (56207410469592594790677275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56207410469592594790677275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (505866694226333353116095475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56207410469592594790677275 + (3776788915769841519409 : Int) * 9) * (505866694226333353116095475 : Int) = (56241401569834523364351956 : Int) * 9 * 56207410469592594790677275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G001082F00LogY ^ 2) * q11EdgeS000G001082F00LogH5)) = N3.frac (56241401569834523364351956) (505866694226333353116095475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (505866694226333353116095475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (505866694226333353116095475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56241401569834523364351956 : Int) * 505866694226333353116095475 = (56241401569834523364351956 : Int) * 505866694226333353116095475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G001082F00LogY ^ 2) * q11EdgeS000G001082F00LogH5)) = q11EdgeS000G001082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082F00LogY ^ 2) 4 1 q11EdgeS000G001082F00LogH5 q11EdgeS000G001082F00LogH4 q11EdgeS000G001082F00LogH5_exact hBridge32
theorem q11EdgeS000G001082F00LogH3_exact : hsum (q11EdgeS000G001082F00LogY ^ 2) 3 3 = q11EdgeS000G001082F00LogH3 := by
  have hBridge1 : q11EdgeS000G001082F00LogY = N3.frac (61455584903) (2260478840455) := rfl
  have hInt2 : (2260478840455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260478840455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109764588144781344607025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61455584903 : Int) * (61455584903 : Int) * (5109764588144781344607025 : Int) = (3776788915769841519409 : Int) * 2260478840455 * 2260478840455 := rfl
  have hBridge6 : (q11EdgeS000G001082F00LogY * q11EdgeS000G001082F00LogY) = N3.frac (3776788915769841519409) (5109764588144781344607025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F00LogY ^ 2) = (q11EdgeS000G001082F00LogY * q11EdgeS000G001082F00LogY) := pow_two q11EdgeS000G001082F00LogY
  have hBridge8 : (q11EdgeS000G001082F00LogY ^ 2) = N3.frac (3776788915769841519409) (5109764588144781344607025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082F00LogH3 = N3.frac (2586346603793976466163778466807022380900312023509903) (18094018043357075995125463968706679362046813789983125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082F00LogH4 = N3.frac (56241401569834523364351956) (505866694226333353116095475) := rfl
  have hInt19 : (5109764588144781344607025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (505866694226333353116095475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2584859720479582285017923424100954194578116255711875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3776788915769841519409 : Int) * (56241401569834523364351956 : Int) * (2584859720479582285017923424100954194578116255711875 : Int) = (212411902056311592265006100866883760313681114004 : Int) * 5109764588144781344607025 * 505866694226333353116095475 := rfl
  have hBridge23 : ((q11EdgeS000G001082F00LogY ^ 2) * q11EdgeS000G001082F00LogH4) = N3.frac (212411902056311592265006100866883760313681114004) (2584859720479582285017923424100954194578116255711875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2584859720479582285017923424100954194578116255711875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18094018043357075995125463968706679362046813789983125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2584859720479582285017923424100954194578116255711875 + (212411902056311592265006100866883760313681114004 : Int) * 7) * (18094018043357075995125463968706679362046813789983125 : Int) = (2586346603793976466163778466807022380900312023509903 : Int) * 7 * 2584859720479582285017923424100954194578116255711875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G001082F00LogY ^ 2) * q11EdgeS000G001082F00LogH4)) = N3.frac (2586346603793976466163778466807022380900312023509903) (18094018043357075995125463968706679362046813789983125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18094018043357075995125463968706679362046813789983125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18094018043357075995125463968706679362046813789983125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2586346603793976466163778466807022380900312023509903 : Int) * 18094018043357075995125463968706679362046813789983125 = (2586346603793976466163778466807022380900312023509903 : Int) * 18094018043357075995125463968706679362046813789983125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G001082F00LogY ^ 2) * q11EdgeS000G001082F00LogH4)) = q11EdgeS000G001082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082F00LogY ^ 2) 3 2 q11EdgeS000G001082F00LogH4 q11EdgeS000G001082F00LogH3 q11EdgeS000G001082F00LogH4_exact hBridge32
theorem q11EdgeS000G001082F00LogH2_exact : hsum (q11EdgeS000G001082F00LogY ^ 2) 2 4 = q11EdgeS000G001082F00LogH2 := by
  have hBridge1 : q11EdgeS000G001082F00LogY = N3.frac (61455584903) (2260478840455) := rfl
  have hInt2 : (2260478840455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260478840455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109764588144781344607025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61455584903 : Int) * (61455584903 : Int) * (5109764588144781344607025 : Int) = (3776788915769841519409 : Int) * 2260478840455 * 2260478840455 := rfl
  have hBridge6 : (q11EdgeS000G001082F00LogY * q11EdgeS000G001082F00LogY) = N3.frac (3776788915769841519409) (5109764588144781344607025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F00LogY ^ 2) = (q11EdgeS000G001082F00LogY * q11EdgeS000G001082F00LogY) := pow_two q11EdgeS000G001082F00LogY
  have hBridge8 : (q11EdgeS000G001082F00LogY ^ 2) = N3.frac (3776788915769841519409) (5109764588144781344607025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082F00LogH2 = N3.frac (18501002616225290428415954381178778277506908810293779500743757843191579497952) (92456172655198711820777965441620561541211202047704213573755457715684506453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082F00LogH3 = N3.frac (2586346603793976466163778466807022380900312023509903) (18094018043357075995125463968706679362046813789983125) := rfl
  have hInt19 : (5109764588144781344607025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18094018043357075995125463968706679362046813789983125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (92456172655198711820777965441620561541211202047704213573755457715684506453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3776788915769841519409 : Int) * (2586346603793976466163778466807022380900312023509903 : Int) * (92456172655198711820777965441620561541211202047704213573755457715684506453125 : Int) = (9768085185548064260361292854665969264668400752936785992666300054678207327 : Int) * 5109764588144781344607025 * 18094018043357075995125463968706679362046813789983125 := rfl
  have hBridge23 : ((q11EdgeS000G001082F00LogY ^ 2) * q11EdgeS000G001082F00LogH3) = N3.frac (9768085185548064260361292854665969264668400752936785992666300054678207327) (92456172655198711820777965441620561541211202047704213573755457715684506453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (92456172655198711820777965441620561541211202047704213573755457715684506453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (92456172655198711820777965441620561541211202047704213573755457715684506453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 92456172655198711820777965441620561541211202047704213573755457715684506453125 + (9768085185548064260361292854665969264668400752936785992666300054678207327 : Int) * 5) * (92456172655198711820777965441620561541211202047704213573755457715684506453125 : Int) = (18501002616225290428415954381178778277506908810293779500743757843191579497952 : Int) * 5 * 92456172655198711820777965441620561541211202047704213573755457715684506453125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G001082F00LogY ^ 2) * q11EdgeS000G001082F00LogH3)) = N3.frac (18501002616225290428415954381178778277506908810293779500743757843191579497952) (92456172655198711820777965441620561541211202047704213573755457715684506453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (92456172655198711820777965441620561541211202047704213573755457715684506453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (92456172655198711820777965441620561541211202047704213573755457715684506453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18501002616225290428415954381178778277506908810293779500743757843191579497952 : Int) * 92456172655198711820777965441620561541211202047704213573755457715684506453125 = (18501002616225290428415954381178778277506908810293779500743757843191579497952 : Int) * 92456172655198711820777965441620561541211202047704213573755457715684506453125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G001082F00LogY ^ 2) * q11EdgeS000G001082F00LogH3)) = q11EdgeS000G001082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082F00LogY ^ 2) 2 3 q11EdgeS000G001082F00LogH3 q11EdgeS000G001082F00LogH2 q11EdgeS000G001082F00LogH3_exact hBridge32
theorem q11EdgeS000G001082F00LogH1_exact : hsum (q11EdgeS000G001082F00LogY ^ 2) 1 5 = q11EdgeS000G001082F00LogH1 := by
  have hBridge1 : q11EdgeS000G001082F00LogY = N3.frac (61455584903) (2260478840455) := rfl
  have hInt2 : (2260478840455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260478840455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109764588144781344607025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61455584903 : Int) * (61455584903 : Int) * (5109764588144781344607025 : Int) = (3776788915769841519409 : Int) * 2260478840455 * 2260478840455 := rfl
  have hBridge6 : (q11EdgeS000G001082F00LogY * q11EdgeS000G001082F00LogY) = N3.frac (3776788915769841519409) (5109764588144781344607025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F00LogY ^ 2) = (q11EdgeS000G001082F00LogY * q11EdgeS000G001082F00LogY) := pow_two q11EdgeS000G001082F00LogY
  have hBridge8 : (q11EdgeS000G001082F00LogY ^ 2) = N3.frac (3776788915769841519409) (5109764588144781344607025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082F00LogH1 = N3.frac (157546300044589668769086420644143460971030536308866611562652361992633147989138276805669823990986484743) (472429276988934240759267176714783445701186825762443067807440462086015071794456486381623498029708203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082F00LogH2 = N3.frac (18501002616225290428415954381178778277506908810293779500743757843191579497952) (92456172655198711820777965441620561541211202047704213573755457715684506453125) := rfl
  have hInt19 : (5109764588144781344607025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (92456172655198711820777965441620561541211202047704213573755457715684506453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (472429276988934240759267176714783445701186825762443067807440462086015071794456486381623498029708203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3776788915769841519409 : Int) * (18501002616225290428415954381178778277506908810293779500743757843191579497952 : Int) * (472429276988934240759267176714783445701186825762443067807440462086015071794456486381623498029708203125 : Int) = (69874381611588515997361739215645737301594388052255626838874630628124057652781345128657981083750368 : Int) * 5109764588144781344607025 * 92456172655198711820777965441620561541211202047704213573755457715684506453125 := rfl
  have hBridge23 : ((q11EdgeS000G001082F00LogY ^ 2) * q11EdgeS000G001082F00LogH2) = N3.frac (69874381611588515997361739215645737301594388052255626838874630628124057652781345128657981083750368) (472429276988934240759267176714783445701186825762443067807440462086015071794456486381623498029708203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (472429276988934240759267176714783445701186825762443067807440462086015071794456486381623498029708203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (472429276988934240759267176714783445701186825762443067807440462086015071794456486381623498029708203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 472429276988934240759267176714783445701186825762443067807440462086015071794456486381623498029708203125 + (69874381611588515997361739215645737301594388052255626838874630628124057652781345128657981083750368 : Int) * 3) * (472429276988934240759267176714783445701186825762443067807440462086015071794456486381623498029708203125 : Int) = (157546300044589668769086420644143460971030536308866611562652361992633147989138276805669823990986484743 : Int) * 3 * 472429276988934240759267176714783445701186825762443067807440462086015071794456486381623498029708203125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G001082F00LogY ^ 2) * q11EdgeS000G001082F00LogH2)) = N3.frac (157546300044589668769086420644143460971030536308866611562652361992633147989138276805669823990986484743) (472429276988934240759267176714783445701186825762443067807440462086015071794456486381623498029708203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (472429276988934240759267176714783445701186825762443067807440462086015071794456486381623498029708203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (472429276988934240759267176714783445701186825762443067807440462086015071794456486381623498029708203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (157546300044589668769086420644143460971030536308866611562652361992633147989138276805669823990986484743 : Int) * 472429276988934240759267176714783445701186825762443067807440462086015071794456486381623498029708203125 = (157546300044589668769086420644143460971030536308866611562652361992633147989138276805669823990986484743 : Int) * 472429276988934240759267176714783445701186825762443067807440462086015071794456486381623498029708203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G001082F00LogY ^ 2) * q11EdgeS000G001082F00LogH2)) = q11EdgeS000G001082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082F00LogY ^ 2) 1 4 q11EdgeS000G001082F00LogH2 q11EdgeS000G001082F00LogH1 q11EdgeS000G001082F00LogH2_exact hBridge32
theorem q11EdgeS000G001082F00LogH0_exact : hsum (q11EdgeS000G001082F00LogY ^ 2) 0 6 = q11EdgeS000G001082F00LogH0 := by
  have hBridge1 : q11EdgeS000G001082F00LogY = N3.frac (61455584903) (2260478840455) := rfl
  have hInt2 : (2260478840455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260478840455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109764588144781344607025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61455584903 : Int) * (61455584903 : Int) * (5109764588144781344607025 : Int) = (3776788915769841519409 : Int) * 2260478840455 * 2260478840455 := rfl
  have hBridge6 : (q11EdgeS000G001082F00LogY * q11EdgeS000G001082F00LogY) = N3.frac (3776788915769841519409) (5109764588144781344607025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F00LogY ^ 2) = (q11EdgeS000G001082F00LogY * q11EdgeS000G001082F00LogY) := pow_two q11EdgeS000G001082F00LogY
  have hBridge8 : (q11EdgeS000G001082F00LogY ^ 2) = N3.frac (3776788915769841519409) (5109764588144781344607025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082F00LogH0 = N3.frac (2414597409080627353196286407180113682437193921708067102877653331358104236313338624385899757349213679589582828627326456918830012) (2414002389960898397246552206776892716729291281735917960404285341074567790426197221016145204984769843893763446967746122001953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082F00LogH1 = N3.frac (157546300044589668769086420644143460971030536308866611562652361992633147989138276805669823990986484743) (472429276988934240759267176714783445701186825762443067807440462086015071794456486381623498029708203125) := rfl
  have hInt19 : (5109764588144781344607025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (472429276988934240759267176714783445701186825762443067807440462086015071794456486381623498029708203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2414002389960898397246552206776892716729291281735917960404285341074567790426197221016145204984769843893763446967746122001953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3776788915769841519409 : Int) * (157546300044589668769086420644143460971030536308866611562652361992633147989138276805669823990986484743 : Int) * (2414002389960898397246552206776892716729291281735917960404285341074567790426197221016145204984769843893763446967746122001953125 : Int) = (595019119728955949734200403220965707902639972149142473367990283536445887141403369754552364443835695819381659580334916876887 : Int) * 5109764588144781344607025 * 472429276988934240759267176714783445701186825762443067807440462086015071794456486381623498029708203125 := rfl
  have hBridge23 : ((q11EdgeS000G001082F00LogY ^ 2) * q11EdgeS000G001082F00LogH1) = N3.frac (595019119728955949734200403220965707902639972149142473367990283536445887141403369754552364443835695819381659580334916876887) (2414002389960898397246552206776892716729291281735917960404285341074567790426197221016145204984769843893763446967746122001953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2414002389960898397246552206776892716729291281735917960404285341074567790426197221016145204984769843893763446967746122001953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2414002389960898397246552206776892716729291281735917960404285341074567790426197221016145204984769843893763446967746122001953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2414002389960898397246552206776892716729291281735917960404285341074567790426197221016145204984769843893763446967746122001953125 + (595019119728955949734200403220965707902639972149142473367990283536445887141403369754552364443835695819381659580334916876887 : Int) * 1) * (2414002389960898397246552206776892716729291281735917960404285341074567790426197221016145204984769843893763446967746122001953125 : Int) = (2414597409080627353196286407180113682437193921708067102877653331358104236313338624385899757349213679589582828627326456918830012 : Int) * 1 * 2414002389960898397246552206776892716729291281735917960404285341074567790426197221016145204984769843893763446967746122001953125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G001082F00LogY ^ 2) * q11EdgeS000G001082F00LogH1)) = N3.frac (2414597409080627353196286407180113682437193921708067102877653331358104236313338624385899757349213679589582828627326456918830012) (2414002389960898397246552206776892716729291281735917960404285341074567790426197221016145204984769843893763446967746122001953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2414002389960898397246552206776892716729291281735917960404285341074567790426197221016145204984769843893763446967746122001953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2414002389960898397246552206776892716729291281735917960404285341074567790426197221016145204984769843893763446967746122001953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2414597409080627353196286407180113682437193921708067102877653331358104236313338624385899757349213679589582828627326456918830012 : Int) * 2414002389960898397246552206776892716729291281735917960404285341074567790426197221016145204984769843893763446967746122001953125 = (2414597409080627353196286407180113682437193921708067102877653331358104236313338624385899757349213679589582828627326456918830012 : Int) * 2414002389960898397246552206776892716729291281735917960404285341074567790426197221016145204984769843893763446967746122001953125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G001082F00LogY ^ 2) * q11EdgeS000G001082F00LogH1)) = q11EdgeS000G001082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082F00LogY ^ 2) 0 5 q11EdgeS000G001082F00LogH1 q11EdgeS000G001082F00LogH0 q11EdgeS000G001082F00LogH1_exact hBridge32
theorem q11EdgeS000G001082F00LogP0_exact : (q11EdgeS000G001082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G001082F00LogP0 := by
  have hBridge1 : q11EdgeS000G001082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G001082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G001082F00LogP1_exact : (q11EdgeS000G001082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G001082F00LogP1 := by
  have hBridge1 : q11EdgeS000G001082F00LogP1 = N3.frac (3776788915769841519409) (5109764588144781344607025) := rfl
  have hBridge2 : q11EdgeS000G001082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G001082F00LogY = N3.frac (61455584903) (2260478840455) := rfl
  have hInt4 : (2260478840455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260478840455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5109764588144781344607025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61455584903 : Int) * (61455584903 : Int) * (5109764588144781344607025 : Int) = (3776788915769841519409 : Int) * 2260478840455 * 2260478840455 := rfl
  have hBridge8 : (q11EdgeS000G001082F00LogY * q11EdgeS000G001082F00LogY) = N3.frac (3776788915769841519409) (5109764588144781344607025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082F00LogY ^ 2) = (q11EdgeS000G001082F00LogY * q11EdgeS000G001082F00LogY) := pow_two q11EdgeS000G001082F00LogY
  have hBridge10 : (q11EdgeS000G001082F00LogY ^ 2) = N3.frac (3776788915769841519409) (5109764588144781344607025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5109764588144781344607025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5109764588144781344607025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3776788915769841519409 : Int) * (5109764588144781344607025 : Int) = (3776788915769841519409 : Int) * 1 * 5109764588144781344607025 := rfl
  have hBridge15 : (q11EdgeS000G001082F00LogP0 * (q11EdgeS000G001082F00LogY ^ 2)) = N3.frac (3776788915769841519409) (5109764588144781344607025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5109764588144781344607025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5109764588144781344607025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3776788915769841519409 : Int) * 5109764588144781344607025 = (3776788915769841519409 : Int) * 5109764588144781344607025 := rfl
  have hBridge19 : (q11EdgeS000G001082F00LogP0 * (q11EdgeS000G001082F00LogY ^ 2)) = q11EdgeS000G001082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082F00LogY ^ 2) 0 q11EdgeS000G001082F00LogP0 q11EdgeS000G001082F00LogP1 q11EdgeS000G001082F00LogP0_exact hBridge19
theorem q11EdgeS000G001082F00LogP2_exact : (q11EdgeS000G001082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G001082F00LogP2 := by
  have hBridge1 : q11EdgeS000G001082F00LogP2 = N3.frac (14264134514281935059213993067475957723709281) (26109694146258406919372963879807618127051679350625) := rfl
  have hBridge2 : q11EdgeS000G001082F00LogP1 = N3.frac (3776788915769841519409) (5109764588144781344607025) := rfl
  have hBridge3 : q11EdgeS000G001082F00LogY = N3.frac (61455584903) (2260478840455) := rfl
  have hInt4 : (2260478840455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260478840455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5109764588144781344607025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61455584903 : Int) * (61455584903 : Int) * (5109764588144781344607025 : Int) = (3776788915769841519409 : Int) * 2260478840455 * 2260478840455 := rfl
  have hBridge8 : (q11EdgeS000G001082F00LogY * q11EdgeS000G001082F00LogY) = N3.frac (3776788915769841519409) (5109764588144781344607025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082F00LogY ^ 2) = (q11EdgeS000G001082F00LogY * q11EdgeS000G001082F00LogY) := pow_two q11EdgeS000G001082F00LogY
  have hBridge10 : (q11EdgeS000G001082F00LogY ^ 2) = N3.frac (3776788915769841519409) (5109764588144781344607025) := hBridge9.trans hBridge8
  have hInt11 : (5109764588144781344607025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5109764588144781344607025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26109694146258406919372963879807618127051679350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3776788915769841519409 : Int) * (3776788915769841519409 : Int) * (26109694146258406919372963879807618127051679350625 : Int) = (14264134514281935059213993067475957723709281 : Int) * 5109764588144781344607025 * 5109764588144781344607025 := rfl
  have hBridge15 : (q11EdgeS000G001082F00LogP1 * (q11EdgeS000G001082F00LogY ^ 2)) = N3.frac (14264134514281935059213993067475957723709281) (26109694146258406919372963879807618127051679350625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26109694146258406919372963879807618127051679350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26109694146258406919372963879807618127051679350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14264134514281935059213993067475957723709281 : Int) * 26109694146258406919372963879807618127051679350625 = (14264134514281935059213993067475957723709281 : Int) * 26109694146258406919372963879807618127051679350625 := rfl
  have hBridge19 : (q11EdgeS000G001082F00LogP1 * (q11EdgeS000G001082F00LogY ^ 2)) = q11EdgeS000G001082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082F00LogY ^ 2) 1 q11EdgeS000G001082F00LogP1 q11EdgeS000G001082F00LogP2 q11EdgeS000G001082F00LogP1_exact hBridge19
theorem q11EdgeS000G001082F00LogP3_exact : (q11EdgeS000G001082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G001082F00LogP3 := by
  have hBridge1 : q11EdgeS000G001082F00LogP3 = N3.frac (53872625126590044503918440726716010968253529118017916908434934929) (133414390555842296999679603811862282166249930804767984954914080397813140625) := rfl
  have hBridge2 : q11EdgeS000G001082F00LogP2 = N3.frac (14264134514281935059213993067475957723709281) (26109694146258406919372963879807618127051679350625) := rfl
  have hBridge3 : q11EdgeS000G001082F00LogY = N3.frac (61455584903) (2260478840455) := rfl
  have hInt4 : (2260478840455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260478840455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5109764588144781344607025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61455584903 : Int) * (61455584903 : Int) * (5109764588144781344607025 : Int) = (3776788915769841519409 : Int) * 2260478840455 * 2260478840455 := rfl
  have hBridge8 : (q11EdgeS000G001082F00LogY * q11EdgeS000G001082F00LogY) = N3.frac (3776788915769841519409) (5109764588144781344607025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082F00LogY ^ 2) = (q11EdgeS000G001082F00LogY * q11EdgeS000G001082F00LogY) := pow_two q11EdgeS000G001082F00LogY
  have hBridge10 : (q11EdgeS000G001082F00LogY ^ 2) = N3.frac (3776788915769841519409) (5109764588144781344607025) := hBridge9.trans hBridge8
  have hInt11 : (26109694146258406919372963879807618127051679350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5109764588144781344607025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (133414390555842296999679603811862282166249930804767984954914080397813140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14264134514281935059213993067475957723709281 : Int) * (3776788915769841519409 : Int) * (133414390555842296999679603811862282166249930804767984954914080397813140625 : Int) = (53872625126590044503918440726716010968253529118017916908434934929 : Int) * 26109694146258406919372963879807618127051679350625 * 5109764588144781344607025 := rfl
  have hBridge15 : (q11EdgeS000G001082F00LogP2 * (q11EdgeS000G001082F00LogY ^ 2)) = N3.frac (53872625126590044503918440726716010968253529118017916908434934929) (133414390555842296999679603811862282166249930804767984954914080397813140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (133414390555842296999679603811862282166249930804767984954914080397813140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (133414390555842296999679603811862282166249930804767984954914080397813140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (53872625126590044503918440726716010968253529118017916908434934929 : Int) * 133414390555842296999679603811862282166249930804767984954914080397813140625 = (53872625126590044503918440726716010968253529118017916908434934929 : Int) * 133414390555842296999679603811862282166249930804767984954914080397813140625 := rfl
  have hBridge19 : (q11EdgeS000G001082F00LogP2 * (q11EdgeS000G001082F00LogY ^ 2)) = q11EdgeS000G001082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082F00LogY ^ 2) 2 q11EdgeS000G001082F00LogP2 q11EdgeS000G001082F00LogP3 q11EdgeS000G001082F00LogP2_exact hBridge19
theorem q11EdgeS000G001082F00LogP4_exact : (q11EdgeS000G001082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G001082F00LogP4 := by
  have hBridge1 : q11EdgeS000G001082F00LogP4 = N3.frac (203465533441529135413761391828695076641187505705207601470509469069868174268957405536961) (681716128411160520576143112142544654691467281042486389332525919316039064638465348314031021687890625) := rfl
  have hBridge2 : q11EdgeS000G001082F00LogP3 = N3.frac (53872625126590044503918440726716010968253529118017916908434934929) (133414390555842296999679603811862282166249930804767984954914080397813140625) := rfl
  have hBridge3 : q11EdgeS000G001082F00LogY = N3.frac (61455584903) (2260478840455) := rfl
  have hInt4 : (2260478840455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260478840455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5109764588144781344607025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61455584903 : Int) * (61455584903 : Int) * (5109764588144781344607025 : Int) = (3776788915769841519409 : Int) * 2260478840455 * 2260478840455 := rfl
  have hBridge8 : (q11EdgeS000G001082F00LogY * q11EdgeS000G001082F00LogY) = N3.frac (3776788915769841519409) (5109764588144781344607025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082F00LogY ^ 2) = (q11EdgeS000G001082F00LogY * q11EdgeS000G001082F00LogY) := pow_two q11EdgeS000G001082F00LogY
  have hBridge10 : (q11EdgeS000G001082F00LogY ^ 2) = N3.frac (3776788915769841519409) (5109764588144781344607025) := hBridge9.trans hBridge8
  have hInt11 : (133414390555842296999679603811862282166249930804767984954914080397813140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5109764588144781344607025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (681716128411160520576143112142544654691467281042486389332525919316039064638465348314031021687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53872625126590044503918440726716010968253529118017916908434934929 : Int) * (3776788915769841519409 : Int) * (681716128411160520576143112142544654691467281042486389332525919316039064638465348314031021687890625 : Int) = (203465533441529135413761391828695076641187505705207601470509469069868174268957405536961 : Int) * 133414390555842296999679603811862282166249930804767984954914080397813140625 * 5109764588144781344607025 := rfl
  have hBridge15 : (q11EdgeS000G001082F00LogP3 * (q11EdgeS000G001082F00LogY ^ 2)) = N3.frac (203465533441529135413761391828695076641187505705207601470509469069868174268957405536961) (681716128411160520576143112142544654691467281042486389332525919316039064638465348314031021687890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (681716128411160520576143112142544654691467281042486389332525919316039064638465348314031021687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (681716128411160520576143112142544654691467281042486389332525919316039064638465348314031021687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (203465533441529135413761391828695076641187505705207601470509469069868174268957405536961 : Int) * 681716128411160520576143112142544654691467281042486389332525919316039064638465348314031021687890625 = (203465533441529135413761391828695076641187505705207601470509469069868174268957405536961 : Int) * 681716128411160520576143112142544654691467281042486389332525919316039064638465348314031021687890625 := rfl
  have hBridge19 : (q11EdgeS000G001082F00LogP3 * (q11EdgeS000G001082F00LogY ^ 2)) = q11EdgeS000G001082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082F00LogY ^ 2) 3 q11EdgeS000G001082F00LogP3 q11EdgeS000G001082F00LogP4 q11EdgeS000G001082F00LogP3_exact hBridge19
theorem q11EdgeS000G001082F00LogP5_exact : (q11EdgeS000G001082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G001082F00LogP5 := by
  have hBridge1 : q11EdgeS000G001082F00LogP5 = N3.frac (768446371443165254692217453580859324146697618831136820709721738145447033464355763097700894488191645748376049) (3483408932122508509735284569663625853866221185766115382978766725937327258912261502187799718592741477480178134152591806640625) := rfl
  have hBridge2 : q11EdgeS000G001082F00LogP4 = N3.frac (203465533441529135413761391828695076641187505705207601470509469069868174268957405536961) (681716128411160520576143112142544654691467281042486389332525919316039064638465348314031021687890625) := rfl
  have hBridge3 : q11EdgeS000G001082F00LogY = N3.frac (61455584903) (2260478840455) := rfl
  have hInt4 : (2260478840455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260478840455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5109764588144781344607025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61455584903 : Int) * (61455584903 : Int) * (5109764588144781344607025 : Int) = (3776788915769841519409 : Int) * 2260478840455 * 2260478840455 := rfl
  have hBridge8 : (q11EdgeS000G001082F00LogY * q11EdgeS000G001082F00LogY) = N3.frac (3776788915769841519409) (5109764588144781344607025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082F00LogY ^ 2) = (q11EdgeS000G001082F00LogY * q11EdgeS000G001082F00LogY) := pow_two q11EdgeS000G001082F00LogY
  have hBridge10 : (q11EdgeS000G001082F00LogY ^ 2) = N3.frac (3776788915769841519409) (5109764588144781344607025) := hBridge9.trans hBridge8
  have hInt11 : (681716128411160520576143112142544654691467281042486389332525919316039064638465348314031021687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5109764588144781344607025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3483408932122508509735284569663625853866221185766115382978766725937327258912261502187799718592741477480178134152591806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (203465533441529135413761391828695076641187505705207601470509469069868174268957405536961 : Int) * (3776788915769841519409 : Int) * (3483408932122508509735284569663625853866221185766115382978766725937327258912261502187799718592741477480178134152591806640625 : Int) = (768446371443165254692217453580859324146697618831136820709721738145447033464355763097700894488191645748376049 : Int) * 681716128411160520576143112142544654691467281042486389332525919316039064638465348314031021687890625 * 5109764588144781344607025 := rfl
  have hBridge15 : (q11EdgeS000G001082F00LogP4 * (q11EdgeS000G001082F00LogY ^ 2)) = N3.frac (768446371443165254692217453580859324146697618831136820709721738145447033464355763097700894488191645748376049) (3483408932122508509735284569663625853866221185766115382978766725937327258912261502187799718592741477480178134152591806640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3483408932122508509735284569663625853866221185766115382978766725937327258912261502187799718592741477480178134152591806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3483408932122508509735284569663625853866221185766115382978766725937327258912261502187799718592741477480178134152591806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (768446371443165254692217453580859324146697618831136820709721738145447033464355763097700894488191645748376049 : Int) * 3483408932122508509735284569663625853866221185766115382978766725937327258912261502187799718592741477480178134152591806640625 = (768446371443165254692217453580859324146697618831136820709721738145447033464355763097700894488191645748376049 : Int) * 3483408932122508509735284569663625853866221185766115382978766725937327258912261502187799718592741477480178134152591806640625 := rfl
  have hBridge19 : (q11EdgeS000G001082F00LogP4 * (q11EdgeS000G001082F00LogY ^ 2)) = q11EdgeS000G001082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082F00LogY ^ 2) 4 q11EdgeS000G001082F00LogP4 q11EdgeS000G001082F00LogP5 q11EdgeS000G001082F00LogP4_exact hBridge19
theorem q11EdgeS000G001082F00LogP6_exact : (q11EdgeS000G001082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G001082F00LogP6 := by
  have hBridge1 : q11EdgeS000G001082F00LogP6 = N3.frac (2902259738030101008610857743214249702723757070599311338595464194016194814339300271761494109995046515185481391086406927456464235041) (17799399607386822289782828209882591772107302399339027617686594942203672695353352995000162805408979717493241725757711820980638541920294853926025390625) := rfl
  have hBridge2 : q11EdgeS000G001082F00LogP5 = N3.frac (768446371443165254692217453580859324146697618831136820709721738145447033464355763097700894488191645748376049) (3483408932122508509735284569663625853866221185766115382978766725937327258912261502187799718592741477480178134152591806640625) := rfl
  have hBridge3 : q11EdgeS000G001082F00LogY = N3.frac (61455584903) (2260478840455) := rfl
  have hInt4 : (2260478840455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260478840455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5109764588144781344607025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61455584903 : Int) * (61455584903 : Int) * (5109764588144781344607025 : Int) = (3776788915769841519409 : Int) * 2260478840455 * 2260478840455 := rfl
  have hBridge8 : (q11EdgeS000G001082F00LogY * q11EdgeS000G001082F00LogY) = N3.frac (3776788915769841519409) (5109764588144781344607025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082F00LogY ^ 2) = (q11EdgeS000G001082F00LogY * q11EdgeS000G001082F00LogY) := pow_two q11EdgeS000G001082F00LogY
  have hBridge10 : (q11EdgeS000G001082F00LogY ^ 2) = N3.frac (3776788915769841519409) (5109764588144781344607025) := hBridge9.trans hBridge8
  have hInt11 : (3483408932122508509735284569663625853866221185766115382978766725937327258912261502187799718592741477480178134152591806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5109764588144781344607025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17799399607386822289782828209882591772107302399339027617686594942203672695353352995000162805408979717493241725757711820980638541920294853926025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (768446371443165254692217453580859324146697618831136820709721738145447033464355763097700894488191645748376049 : Int) * (3776788915769841519409 : Int) * (17799399607386822289782828209882591772107302399339027617686594942203672695353352995000162805408979717493241725757711820980638541920294853926025390625 : Int) = (2902259738030101008610857743214249702723757070599311338595464194016194814339300271761494109995046515185481391086406927456464235041 : Int) * 3483408932122508509735284569663625853866221185766115382978766725937327258912261502187799718592741477480178134152591806640625 * 5109764588144781344607025 := rfl
  have hBridge15 : (q11EdgeS000G001082F00LogP5 * (q11EdgeS000G001082F00LogY ^ 2)) = N3.frac (2902259738030101008610857743214249702723757070599311338595464194016194814339300271761494109995046515185481391086406927456464235041) (17799399607386822289782828209882591772107302399339027617686594942203672695353352995000162805408979717493241725757711820980638541920294853926025390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17799399607386822289782828209882591772107302399339027617686594942203672695353352995000162805408979717493241725757711820980638541920294853926025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17799399607386822289782828209882591772107302399339027617686594942203672695353352995000162805408979717493241725757711820980638541920294853926025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2902259738030101008610857743214249702723757070599311338595464194016194814339300271761494109995046515185481391086406927456464235041 : Int) * 17799399607386822289782828209882591772107302399339027617686594942203672695353352995000162805408979717493241725757711820980638541920294853926025390625 = (2902259738030101008610857743214249702723757070599311338595464194016194814339300271761494109995046515185481391086406927456464235041 : Int) * 17799399607386822289782828209882591772107302399339027617686594942203672695353352995000162805408979717493241725757711820980638541920294853926025390625 := rfl
  have hBridge19 : (q11EdgeS000G001082F00LogP5 * (q11EdgeS000G001082F00LogY ^ 2)) = q11EdgeS000G001082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082F00LogY ^ 2) 5 q11EdgeS000G001082F00LogP5 q11EdgeS000G001082F00LogP6 q11EdgeS000G001082F00LogP5_exact hBridge19
def q11EdgeS000G001082F00LogPositive : QI := ⟨((2346169683871 : Rat) / 1099511627776), ((2346169683873 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G001082F00LogPositive_exact : logPos q11EdgeS000G001082F00LogArgument q11EdgeS000G001082F00LogK = q11EdgeS000G001082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G001082F00LogArgument q11EdgeS000G001082F00LogK q11EdgeS000G001082F00LogDown q11EdgeS000G001082F00LogUp q11EdgeS000G001082F00LogY q11EdgeS000G001082F00LogH0 q11EdgeS000G001082F00LogP6 q11EdgeS000G001082F00LogPositive
    q11EdgeS000G001082F00LogDown_exact q11EdgeS000G001082F00LogUp_exact q11EdgeS000G001082F00LogY_exact q11EdgeS000G001082F00LogH0_exact q11EdgeS000G001082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082F00LogDown = N3.frac (1160967212679) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G001082F00LogUp = N3.frac (145120901585) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G001082F00LogY = N3.frac (61455584903) (2260478840455) := rfl
  have hBridge7 : q11EdgeS000G001082F00LogH0 = N3.frac (2414597409080627353196286407180113682437193921708067102877653331358104236313338624385899757349213679589582828627326456918830012) (2414002389960898397246552206776892716729291281735917960404285341074567790426197221016145204984769843893763446967746122001953125) := rfl
  have hBridge8 : q11EdgeS000G001082F00LogP6 = N3.frac (2902259738030101008610857743214249702723757070599311338595464194016194814339300271761494109995046515185481391086406927456464235041) (17799399607386822289782828209882591772107302399339027617686594942203672695353352995000162805408979717493241725757711820980638541920294853926025390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1160967212679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1160967212678 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G001082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2260478840455 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2260478840454 rfl
  have hInt15 : (0 : Int) * 2260478840455 ≤ (61455584903 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61455584903 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G001082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2260478840455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2414002389960898397246552206776892716729291281735917960404285341074567790426197221016145204984769843893763446967746122001953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5456801323314410341797954297121651841200163136672348550659687530805193182592901744417719269797880822660025758807714639647797963245263671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (61455584903 : Int) * (2414597409080627353196286407180113682437193921708067102877653331358104236313338624385899757349213679589582828627326456918830012 : Int) * (5456801323314410341797954297121651841200163136672348550659687530805193182592901744417719269797880822660025758807714639647797963245263671875 : Int) = (148390496080318317476858547720762305224210951020605652620918859926678767191878357542336888773821699506306645719057560019073329581890508836 : Int) * 2260478840455 * 2414002389960898397246552206776892716729291281735917960404285341074567790426197221016145204984769843893763446967746122001953125 := rfl
  have hBridge21 : (q11EdgeS000G001082F00LogY * q11EdgeS000G001082F00LogH0) = N3.frac (148390496080318317476858547720762305224210951020605652620918859926678767191878357542336888773821699506306645719057560019073329581890508836) (5456801323314410341797954297121651841200163136672348550659687530805193182592901744417719269797880822660025758807714639647797963245263671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (5456801323314410341797954297121651841200163136672348550659687530805193182592901744417719269797880822660025758807714639647797963245263671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5456801323314410341797954297121651841200163136672348550659687530805193182592901744417719269797880822660025758807714639647797963245263671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (148390496080318317476858547720762305224210951020605652620918859926678767191878357542336888773821699506306645719057560019073329581890508836 : Int) * (5456801323314410341797954297121651841200163136672348550659687530805193182592901744417719269797880822660025758807714639647797963245263671875 : Int) = (296780992160636634953717095441524610448421902041211305241837719853357534383756715084673777547643399012613291438115120038146659163781017672 : Int) * 1 * 5456801323314410341797954297121651841200163136672348550659687530805193182592901744417719269797880822660025758807714639647797963245263671875 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G001082F00LogY * q11EdgeS000G001082F00LogH0)) = N3.frac (296780992160636634953717095441524610448421902041211305241837719853357534383756715084673777547643399012613291438115120038146659163781017672) (5456801323314410341797954297121651841200163136672348550659687530805193182592901744417719269797880822660025758807714639647797963245263671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2260478840455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17799399607386822289782828209882591772107302399339027617686594942203672695353352995000162805408979717493241725757711820980638541920294853926025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (40235166185300946302255435505645864420703238539495924507655415184549825796834691844634269430907110273843736535539815523364360352245470020434405479346888427734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (61455584903 : Int) * (2902259738030101008610857743214249702723757070599311338595464194016194814339300271761494109995046515185481391086406927456464235041 : Int) * (40235166185300946302255435505645864420703238539495924507655415184549825796834691844634269430907110273843736535539815523364360352245470020434405479346888427734375 : Int) = (178360069741067410504350502125758294725182363007362543062384130546058724969617189700849474642935002023415630422837228339508099632745123186023 : Int) * 2260478840455 * 17799399607386822289782828209882591772107302399339027617686594942203672695353352995000162805408979717493241725757711820980638541920294853926025390625 := rfl
  have hBridge31 : (q11EdgeS000G001082F00LogY * q11EdgeS000G001082F00LogP6) = N3.frac (178360069741067410504350502125758294725182363007362543062384130546058724969617189700849474642935002023415630422837228339508099632745123186023) (40235166185300946302255435505645864420703238539495924507655415184549825796834691844634269430907110273843736535539815523364360352245470020434405479346888427734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2260478840455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2260478840455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5109764588144781344607025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (61455584903 : Int) * (61455584903 : Int) * (5109764588144781344607025 : Int) = (3776788915769841519409 : Int) * 2260478840455 * 2260478840455 := rfl
  have hBridge36 : (q11EdgeS000G001082F00LogY * q11EdgeS000G001082F00LogY) = N3.frac (3776788915769841519409) (5109764588144781344607025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G001082F00LogY ^ 2) = (q11EdgeS000G001082F00LogY * q11EdgeS000G001082F00LogY) := pow_two q11EdgeS000G001082F00LogY
  have hBridge38 : (q11EdgeS000G001082F00LogY ^ 2) = N3.frac (3776788915769841519409) (5109764588144781344607025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5109764588144781344607025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5109764588144781344607025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5109764588144781344607025 - (3776788915769841519409 : Int) * 1) * (5109764588144781344607025 : Int) = (5105987799229011503087616 : Int) * 1 * 5109764588144781344607025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G001082F00LogY ^ 2)) = N3.frac (5105987799229011503087616) (5109764588144781344607025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (40235166185300946302255435505645864420703238539495924507655415184549825796834691844634269430907110273843736535539815523364360352245470020434405479346888427734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5109764588144781344607025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (40205427099076628743437950249552934678658046346827068530789062607435619350233752907146713740983624972013784032399376364093490753321658125832911270707200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5105987799229011503087616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (178360069741067410504350502125758294725182363007362543062384130546058724969617189700849474642935002023415630422837228339508099632745123186023 : Int) * 5109764588144781344607025 * (40205427099076628743437950249552934678658046346827068530789062607435619350233752907146713740983624972013784032399376364093490753321658125832911270707200000000000 : Int) = (178360069741067410504350502125758294725182363007362543062384130546058724969617189700849474642935002023415630422837228339508099632745123186023 : Int) * 40235166185300946302255435505645864420703238539495924507655415184549825796834691844634269430907110273843736535539815523364360352245470020434405479346888427734375 * (5105987799229011503087616 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G001082F00LogY * q11EdgeS000G001082F00LogP6) / ((1 : Rat) - (q11EdgeS000G001082F00LogY ^ 2))) = N3.frac (178360069741067410504350502125758294725182363007362543062384130546058724969617189700849474642935002023415630422837228339508099632745123186023) (40205427099076628743437950249552934678658046346827068530789062607435619350233752907146713740983624972013784032399376364093490753321658125832911270707200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (40205427099076628743437950249552934678658046346827068530789062607435619350233752907146713740983624972013784032399376364093490753321658125832911270707200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20102713549538314371718975124776467339329023173413534265394531303717809675116876453573356870491812486006892016199688182046745376660829062916455635353600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (178360069741067410504350502125758294725182363007362543062384130546058724969617189700849474642935002023415630422837228339508099632745123186023 : Int) * (20102713549538314371718975124776467339329023173413534265394531303717809675116876453573356870491812486006892016199688182046745376660829062916455635353600000000000 : Int) = (178360069741067410504350502125758294725182363007362543062384130546058724969617189700849474642935002023415630422837228339508099632745123186023 : Int) * 1 * 40205427099076628743437950249552934678658046346827068530789062607435619350233752907146713740983624972013784032399376364093490753321658125832911270707200000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G001082F00LogY * q11EdgeS000G001082F00LogP6) / ((1 : Rat) - (q11EdgeS000G001082F00LogY ^ 2)))) = N3.frac (178360069741067410504350502125758294725182363007362543062384130546058724969617189700849474642935002023415630422837228339508099632745123186023) (20102713549538314371718975124776467339329023173413534265394531303717809675116876453573356870491812486006892016199688182046745376660829062916455635353600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS000G001082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G001082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G001082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G001082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((145120901585 : Int) * 1099511627776 - (1160967212679 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G001082F00LogUp - q11EdgeS000G001082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1160967212679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1160967212679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1160967212679 : Int) = (1 : Int) * 1099511627776 * (1160967212679 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G001082F00LogUp - q11EdgeS000G001082F00LogDown) / q11EdgeS000G001082F00LogDown) = N3.frac (1) (1160967212679) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5456801323314410341797954297121651841200163136672348550659687530805193182592901744417719269797880822660025758807714639647797963245263671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (20102713549538314371718975124776467339329023173413534265394531303717809675116876453573356870491812486006892016199688182046745376660829062916455635353600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4643726829943350619867083253823363955385004353058526415306136731158814034951998460775445437083608684267592055742127970052798182008651513533701251766681600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((296780992160636634953717095441524610448421902041211305241837719853357534383756715084673777547643399012613291438115120038146659163781017672 : Int) * 20102713549538314371718975124776467339329023173413534265394531303717809675116876453573356870491812486006892016199688182046745376660829062916455635353600000000000 - (178360069741067410504350502125758294725182363007362543062384130546058724969617189700849474642935002023415630422837228339508099632745123186023 : Int) * 5456801323314410341797954297121651841200163136672348550659687530805193182592901744417719269797880822660025758807714639647797963245263671875) * (4643726829943350619867083253823363955385004353058526415306136731158814034951998460775445437083608684267592055742127970052798182008651513533701251766681600000000000 : Int) = (252560020835881927833571789829630529136800538560830724548368481517381159914916594713016040847678175674274497990443443924275348961071383094877604924373896320753679 : Int) * 5456801323314410341797954297121651841200163136672348550659687530805193182592901744417719269797880822660025758807714639647797963245263671875 * 20102713549538314371718975124776467339329023173413534265394531303717809675116876453573356870491812486006892016199688182046745376660829062916455635353600000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G001082F00LogY * q11EdgeS000G001082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G001082F00LogY * q11EdgeS000G001082F00LogP6) / ((1 : Rat) - (q11EdgeS000G001082F00LogY ^ 2))))) = N3.frac (252560020835881927833571789829630529136800538560830724548368481517381159914916594713016040847678175674274497990443443924275348961071383094877604924373896320753679) (4643726829943350619867083253823363955385004353058526415306136731158814034951998460775445437083608684267592055742127970052798182008651513533701251766681600000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G001082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (4643726829943350619867083253823363955385004353058526415306136731158814034951998460775445437083608684267592055742127970052798182008651513533701251766681600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (45348894823665533397139484900618788626806683135337172024473991515222793310078109968510209346519616057300703669356718457546857246178237436852551286784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((252560020835881927833571789829630529136800538560830724548368481517381159914916594713016040847678175674274497990443443924275348961071383094877604924373896320753679 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 4643726829943350619867083253823363955385004353058526415306136731158814034951998460775445437083608684267592055742127970052798182008651513533701251766681600000000000) * (45348894823665533397139484900618788626806683135337172024473991515222793310078109968510209346519616057300703669356718457546857246178237436852551286784000000000000000000000 : Int) = (96766782219075197495038046843143314457317903497823636144814320986277530580586008880560693235420255135902305731524562049629987843027485774171841218238975925269745295019159 : Int) * 4643726829943350619867083253823363955385004353058526415306136731158814034951998460775445437083608684267592055742127970052798182008651513533701251766681600000000000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G001082F00LogY * q11EdgeS000G001082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G001082F00LogY * q11EdgeS000G001082F00LogP6) / ((1 : Rat) - (q11EdgeS000G001082F00LogY ^ 2))))) + ((q11EdgeS000G001082F00LogK : Rat) * L2.lo)) = N3.frac (96766782219075197495038046843143314457317903497823636144814320986277530580586008880560693235420255135902305731524562049629987843027485774171841218238975925269745295019159) (45348894823665533397139484900618788626806683135337172024473991515222793310078109968510209346519616057300703669356718457546857246178237436852551286784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5456801323314410341797954297121651841200163136672348550659687530805193182592901744417719269797880822660025758807714639647797963245263671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (20102713549538314371718975124776467339329023173413534265394531303717809675116876453573356870491812486006892016199688182046745376660829062916455635353600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (928745365988670123973416650764672791077000870611705283061227346231762806990399692155089087416721736853518411148425594010559636401730302706740250353336320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((296780992160636634953717095441524610448421902041211305241837719853357534383756715084673777547643399012613291438115120038146659163781017672 : Int) * 20102713549538314371718975124776467339329023173413534265394531303717809675116876453573356870491812486006892016199688182046745376660829062916455635353600000000000 + (178360069741067410504350502125758294725182363007362543062384130546058724969617189700849474642935002023415630422837228339508099632745123186023 : Int) * 5456801323314410341797954297121651841200163136672348550659687530805193182592901744417719269797880822660025758807714639647797963245263671875) * (928745365988670123973416650764672791077000870611705283061227346231762806990399692155089087416721736853518411148425594010559636401730302706740250353336320000000000 : Int) = (50512004167176385583194828410000734557962094108586211342280546645356530961947612605059034356728263463213391055095882971818674043284436517546069390940428646539261 : Int) * 5456801323314410341797954297121651841200163136672348550659687530805193182592901744417719269797880822660025758807714639647797963245263671875 * 20102713549538314371718975124776467339329023173413534265394531303717809675116876453573356870491812486006892016199688182046745376660829062916455635353600000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G001082F00LogY * q11EdgeS000G001082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G001082F00LogY * q11EdgeS000G001082F00LogP6) / ((1 : Rat) - (q11EdgeS000G001082F00LogY ^ 2))))) = N3.frac (50512004167176385583194828410000734557962094108586211342280546645356530961947612605059034356728263463213391055095882971818674043284436517546069390940428646539261) (928745365988670123973416650764672791077000870611705283061227346231762806990399692155089087416721736853518411148425594010559636401730302706740250353336320000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (928745365988670123973416650764672791077000870611705283061227346231762806990399692155089087416721736853518411148425594010559636401730302706740250353336320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1160967212679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (928745365988670123973416650764672791077000870611705283061227346231762806990399692155089087416721736853518411148425594010559636401730302706740250353336320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((50512004167176385583194828410000734557962094108586211342280546645356530961947612605059034356728263463213391055095882971818674043284436517546069390940428646539261 : Int) * 1160967212679 + (1 : Int) * 928745365988670123973416650764672791077000870611705283061227346231762806990399692155089087416721736853518411148425594010559636401730302706740250353336320000000000) * (928745365988670123973416650764672791077000870611705283061227346231762806990399692155089087416721736853518411148425594010559636401730302706740250353336320000000000 : Int) = (50512004167976361117254516166580451525926771624241136519859128500677153286696832351745282274774657654631107062807640159593708695607857264999639694858508646539261 : Int) * 928745365988670123973416650764672791077000870611705283061227346231762806990399692155089087416721736853518411148425594010559636401730302706740250353336320000000000 * 1160967212679 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G001082F00LogY * q11EdgeS000G001082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G001082F00LogY * q11EdgeS000G001082F00LogP6) / ((1 : Rat) - (q11EdgeS000G001082F00LogY ^ 2))))) + ((q11EdgeS000G001082F00LogUp - q11EdgeS000G001082F00LogDown) / q11EdgeS000G001082F00LogDown)) = N3.frac (50512004167976361117254516166580451525926771624241136519859128500677153286696832351745282274774657654631107062807640159593708695607857264999639694858508646539261) (928745365988670123973416650764672791077000870611705283061227346231762806990399692155089087416721736853518411148425594010559636401730302706740250353336320000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G001082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (928745365988670123973416650764672791077000870611705283061227346231762806990399692155089087416721736853518411148425594010559636401730302706740250353336320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (45348894823665533397139484900618788626806683135337172024473991515222793310078109968510209346519616057300703669356718457546857246178237436852551286784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((50512004167976361117254516166580451525926771624241136519859128500677153286696832351745282274774657654631107062807640159593708695607857264999639694858508646539261 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 928745365988670123973416650764672791077000870611705283061227346231762806990399692155089087416721736853518411148425594010559636401730302706740250353336320000000000) * (45348894823665533397139484900618788626806683135337172024473991515222793310078109968510209346519616057300703669356718457546857246178237436852551286784000000000000000000000 : Int) = (96766782219114258801352812189755636531072147338857279210410826592187493332192317252037126952520363612281283989677350945396550056740320609526128211363434923829742655910761 : Int) * 928745365988670123973416650764672791077000870611705283061227346231762806990399692155089087416721736853518411148425594010559636401730302706740250353336320000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G001082F00LogY * q11EdgeS000G001082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G001082F00LogY * q11EdgeS000G001082F00LogP6) / ((1 : Rat) - (q11EdgeS000G001082F00LogY ^ 2))))) + ((q11EdgeS000G001082F00LogUp - q11EdgeS000G001082F00LogDown) / q11EdgeS000G001082F00LogDown)) + ((q11EdgeS000G001082F00LogK : Rat) * L2.hi)) = N3.frac (96766782219114258801352812189755636531072147338857279210410826592187493332192317252037126952520363612281283989677350945396550056740320609526128211363434923829742655910761) (45348894823665533397139484900618788626806683135337172024473991515222793310078109968510209346519616057300703669356718457546857246178237436852551286784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (45348894823665533397139484900618788626806683135337172024473991515222793310078109968510209346519616057300703669356718457546857246178237436852551286784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2346169683871 : Int) * 45348894823665533397139484900618788626806683135337172024473991515222793310078109968510209346519616057300703669356718457546857246178237436852551286784000000000000000000000 ≤ (96766782219075197495038046843143314457317903497823636144814320986277530580586008880560693235420255135902305731524562049629987843027485774171841218238975925269745295019159 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2471055312622582579682658579436182135670253296653580566368143114208025099707755479959604659680923859683803841522032354681105328037098455115739499749381211432857196560384 rfl
  have hInt114 : (96766782219075197495038046843143314457317903497823636144814320986277530580586008880560693235420255135902305731524562049629987843027485774171841218238975925269745295019159 : Int) * 1099511627776 < ((2346169683871 : Int)+1) * 45348894823665533397139484900618788626806683135337172024473991515222793310078109968510209346519616057300703669356718457546857246178237436852551286784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42877839511042950817456826321182606491136429838683591458105848401014768210370354488550604686838692197616899827834686102865751918141138981736811787034618788567142803439615 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G001082F00LogY * q11EdgeS000G001082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G001082F00LogY * q11EdgeS000G001082F00LogP6) / ((1 : Rat) - (q11EdgeS000G001082F00LogY ^ 2))))) + ((q11EdgeS000G001082F00LogK : Rat) * L2.lo))) = N3.frac (2346169683871) 1099511627776 := root129_rdn_cert (2346169683871 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (45348894823665533397139484900618788626806683135337172024473991515222793310078109968510209346519616057300703669356718457546857246178237436852551286784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2346169683873 : Int)-1) * 45348894823665533397139484900618788626806683135337172024473991515222793310078109968510209346519616057300703669356718457546857246178237436852551286784000000000000000000000 < (96766782219114258801352812189755636531072147338857279210410826592187493332192317252037126952520363612281283989677350945396550056740320609526128211363434923829742655910761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70520978161643259734264211521966551787039594705031713466462313165308021898970223559952522786938691669161870555728808107266525687906488401621879038919483622294904897535 rfl
  have hInt118 : (96766782219114258801352812189755636531072147338857279210410826592187493332192317252037126952520363612281283989677350945396550056740320609526128211363434923829742655910761 : Int) * 1099511627776 ≤ (2346169683873 : Int) * 45348894823665533397139484900618788626806683135337172024473991515222793310078109968510209346519616057300703669356718457546857246178237436852551286784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45278373845503890137405220689096822075019643540632140311007529202057485288179139744950256823732677365631541798800989649439590720490330948450929407745080516377705095102464 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G001082F00LogY * q11EdgeS000G001082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G001082F00LogY * q11EdgeS000G001082F00LogP6) / ((1 : Rat) - (q11EdgeS000G001082F00LogY ^ 2))))) + ((q11EdgeS000G001082F00LogUp - q11EdgeS000G001082F00LogDown) / q11EdgeS000G001082F00LogDown)) + ((q11EdgeS000G001082F00LogK : Rat) * L2.hi))) = N3.frac (2346169683873) 1099511627776 := root129_rup_cert (2346169683873 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G001082F00LogPositive.lo = N3.frac (2346169683871) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G001082F00LogPositive.hi = N3.frac (2346169683873) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2346169683871 : Int) * 1099511627776 = (2346169683871 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G001082F00LogY * q11EdgeS000G001082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G001082F00LogY * q11EdgeS000G001082F00LogP6) / ((1 : Rat) - (q11EdgeS000G001082F00LogY ^ 2))))) + ((q11EdgeS000G001082F00LogK : Rat) * L2.lo))) = q11EdgeS000G001082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2346169683873 : Int) * 1099511627776 = (2346169683873 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G001082F00LogY * q11EdgeS000G001082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G001082F00LogY * q11EdgeS000G001082F00LogP6) / ((1 : Rat) - (q11EdgeS000G001082F00LogY ^ 2))))) + ((q11EdgeS000G001082F00LogUp - q11EdgeS000G001082F00LogDown) / q11EdgeS000G001082F00LogDown)) + ((q11EdgeS000G001082F00LogK : Rat) * L2.hi))) = q11EdgeS000G001082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G001082F00LogValue : QI := ⟨((2346169683871 : Rat) / 1099511627776), ((2346169683873 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G001082F00LogValue_exact : logI q11EdgeS000G001082F00LogArgument = q11EdgeS000G001082F00LogValue := by
  refine q11LogI082_exact q11EdgeS000G001082F00LogArgument q11EdgeS000G001082F00LogK q11EdgeS000G001082F00LogPositive q11EdgeS000G001082F00LogValue q11EdgeS000G001082F00LogK_exact q11EdgeS000G001082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082F00LogArgument = N3.frac (13198704050814367002801768101901263105543401) (1562504136309100557352723993072110025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562504136309100557352723993072110025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562504136309100557352723993072110024999999 rfl
  have hInt7 : (0 : Int) * 1562504136309100557352723993072110025000000 < (13198704050814367002801768101901263105543401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13198704050814367002801768101901263105543400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G001082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G001082F00LogPositive.lo = N3.frac (2346169683871) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G001082F00LogPositive.hi = N3.frac (2346169683873) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G001082F00LogValue.lo = N3.frac (2346169683871) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G001082F00LogValue.hi = N3.frac (2346169683873) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2346169683871 : Int) * 1099511627776 = (2346169683871 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G001082F00LogPositive.lo = q11EdgeS000G001082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2346169683873 : Int) * 1099511627776 = (2346169683873 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G001082F00LogPositive.hi = q11EdgeS000G001082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G001082F00AtanMagnitude : Rat := ((3633000578751986326701 : Rat) / 3293266175000000000)
def q11EdgeS000G001082F00AtanReduced : Rat := ((3293266175000000000 : Rat) / 3633000578751986326701)
def q11EdgeS000G001082F00AtanRatio : Rat := ((3293266175000000000 : Rat) / 3633000578751986326701)
def q11EdgeS000G001082F00AtanDown : Rat := ((498346253 : Rat) / 549755813888)
def q11EdgeS000G001082F00AtanUp : Rat := ((996692507 : Rat) / 1099511627776)
def q11EdgeS000G001082F00AtanIndex : Nat := 0
theorem q11EdgeS000G001082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G001082F00AtanArgument = q11EdgeS000G001082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G001082F00AtanArgument = N3.frac (3633000578751986326701) (3293266175000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3293266175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3293266174999999999 rfl
  have hInt5 : (0 : Int) * 3293266175000000000 ≤ (3633000578751986326701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3633000578751986326701 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G001082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G001082F00AtanMagnitude = N3.frac (3633000578751986326701) (3293266175000000000) := rfl
  have hInt8 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3633000578751986326701 : Int) * 3293266175000000000 = (3633000578751986326701 : Int) * 3293266175000000000 := rfl
  have hBridge11 : q11EdgeS000G001082F00AtanArgument = q11EdgeS000G001082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G001082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G001082F00AtanMagnitude = q11EdgeS000G001082F00AtanReduced := by
  have hBridge1 : q11EdgeS000G001082F00AtanMagnitude = N3.frac (3633000578751986326701) (3293266175000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3293266175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3293266174999999999 rfl
  have hInt5 : (1 : Int) * 3293266175000000000 < (3633000578751986326701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3629707312576986326700 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G001082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3633000578751986326701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3633000578751986326701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3293266175000000000 * (3633000578751986326701 : Int) = (3293266175000000000 : Int) * 1 * (3633000578751986326701 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G001082F00AtanMagnitude) = N3.frac (3293266175000000000) (3633000578751986326701) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G001082F00AtanReduced = N3.frac (3293266175000000000) (3633000578751986326701) := rfl
  have hInt14 : (3633000578751986326701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3633000578751986326701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3293266175000000000 : Int) * 3633000578751986326701 = (3293266175000000000 : Int) * 3633000578751986326701 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G001082F00AtanMagnitude) = q11EdgeS000G001082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G001082F00AtanIndex_exact : atIdx q11EdgeS000G001082F00AtanReduced = q11EdgeS000G001082F00AtanIndex := by
  have hBridge1 : q11EdgeS000G001082F00AtanReduced = N3.frac (3293266175000000000) (3633000578751986326701) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3633000578751986326701 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3633000578751986326700 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3293266175000000000 : Int) * 8 < (1 : Int) * 3633000578751986326701 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3606654449351986326700 rfl
  have hBridge13 : q11EdgeS000G001082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G001082F00AtanIndex]
theorem q11EdgeS000G001082F00AtanRatio_exact : (q11EdgeS000G001082F00AtanReduced - (q11EdgeS000G001082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G001082F00AtanReduced * ((q11EdgeS000G001082F00AtanIndex : Rat) / 4)) = q11EdgeS000G001082F00AtanRatio := by
  have hBridge1 : q11EdgeS000G001082F00AtanReduced = N3.frac (3293266175000000000) (3633000578751986326701) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G001082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G001082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G001082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G001082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3633000578751986326701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3633000578751986326701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3293266175000000000 : Int) * 1 - (0 : Int) * 3633000578751986326701) * (3633000578751986326701 : Int) = (3293266175000000000 : Int) * 3633000578751986326701 * 1 := rfl
  have hBridge16 : (q11EdgeS000G001082F00AtanReduced - ((q11EdgeS000G001082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (3293266175000000000) (3633000578751986326701) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3633000578751986326701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3293266175000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3633000578751986326701 * 1 := rfl
  have hBridge22 : (q11EdgeS000G001082F00AtanReduced * ((q11EdgeS000G001082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G001082F00AtanReduced * ((q11EdgeS000G001082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3633000578751986326701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3633000578751986326701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3293266175000000000 : Int) * 1 * (3633000578751986326701 : Int) = (3293266175000000000 : Int) * 3633000578751986326701 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G001082F00AtanReduced - ((q11EdgeS000G001082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G001082F00AtanReduced * ((q11EdgeS000G001082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3293266175000000000) (3633000578751986326701) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G001082F00AtanRatio = N3.frac (3293266175000000000) (3633000578751986326701) := rfl
  have hInt35 : (3633000578751986326701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3633000578751986326701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3293266175000000000 : Int) * 3633000578751986326701 = (3293266175000000000 : Int) * 3633000578751986326701 := rfl
  have hBridge38 : ((q11EdgeS000G001082F00AtanReduced - ((q11EdgeS000G001082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G001082F00AtanReduced * ((q11EdgeS000G001082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G001082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G001082F00AtanDown_exact : rdn q11EdgeS000G001082F00AtanRatio = q11EdgeS000G001082F00AtanDown := by
  have hBridge1 : q11EdgeS000G001082F00AtanRatio = N3.frac (3293266175000000000) (3633000578751986326701) := rfl
  have hInt2 : 0 < (3633000578751986326701 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (996692506 : Int) * 3633000578751986326701 ≤ (3293266175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1638123672362645597294 rfl
  have hInt4 : (3293266175000000000 : Int) * 1099511627776 < ((996692506 : Int)+1) * 3633000578751986326701 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1994876906389340729406 rfl
  have hBridge5 : (rdn q11EdgeS000G001082F00AtanRatio) = N3.frac (996692506) 1099511627776 := root129_rdn_cert (996692506 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G001082F00AtanDown = N3.frac (498346253) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (996692506 : Int) * 549755813888 = (498346253 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G001082F00AtanRatio) = q11EdgeS000G001082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G001082F00AtanUp_exact : rup q11EdgeS000G001082F00AtanRatio = q11EdgeS000G001082F00AtanUp := by
  have hBridge1 : q11EdgeS000G001082F00AtanRatio = N3.frac (3293266175000000000) (3633000578751986326701) := rfl
  have hInt2 : 0 < (3633000578751986326701 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((996692507 : Int)-1) * 3633000578751986326701 < (3293266175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1638123672362645597293 rfl
  have hInt4 : (3293266175000000000 : Int) * 1099511627776 ≤ (996692507 : Int) * 3633000578751986326701 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1994876906389340729407 rfl
  have hBridge5 : (rup q11EdgeS000G001082F00AtanRatio) = N3.frac (996692507) 1099511627776 := root129_rup_cert (996692507 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G001082F00AtanUp = N3.frac (996692507) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (996692507 : Int) * 1099511627776 = (996692507 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G001082F00AtanRatio) = q11EdgeS000G001082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G001082F00AtanH0 : Rat := ((8737786500781188600215353024934749487635736624798132167658652068843272390232178644842176795628115328224859823119358417837 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G001082F00AtanH1 : Rat := ((9636968008400434930180740613154858860286763112342354335075088740550057132857840721363195558613147 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G001082F00AtanH2 : Rat := ((19131629644159747936374549020698103166631448132136067882649973082809708637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G001082F00AtanH3 : Rat := ((9043035601455400817862346562192347044849613209775 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G001082F00AtanH4 : Rat := ((3324543768799339318181903 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G001082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G001082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G001082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G001082F00AtanP1 : Rat := ((248348987879140009 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G001082F00AtanP2 : Rat := ((61677219780593231105528921424520081 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G001082F00AtanP3 : Rat := ((15317475107709602757120708954435935008420823831020729 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G001082F00AtanP4 : Rat := ((3804079439863600938952431242837518500028336561365955361742501172246561 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G001082F00AtanP5 : Rat := ((944739278701971144359486228588897578475854055962876655190263769989646674835059187759049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G001082F00AtanP6 : Rat := ((234625043675303306585613588880442175298250833199562267964340185849588139644277248986316627075386027691441 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G001082F00AtanH6_exact : hsum (-q11EdgeS000G001082F00AtanDown ^ 2) 6 0 = q11EdgeS000G001082F00AtanH6 := by
  have hBridge1 : q11EdgeS000G001082F00AtanDown = N3.frac (498346253) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (498346253 : Int) * (498346253 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (248348987879140009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G001082F00AtanDown * q11EdgeS000G001082F00AtanDown) = N3.frac (248348987879140009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F00AtanDown ^ 2) = (q11EdgeS000G001082F00AtanDown * q11EdgeS000G001082F00AtanDown) := pow_two q11EdgeS000G001082F00AtanDown
  have hBridge8 : (q11EdgeS000G001082F00AtanDown ^ 2) = N3.frac (248348987879140009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082F00AtanDown ^ 2)) = N3.frac (-248348987879140009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (248348987879140009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G001082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G001082F00AtanH5_exact : hsum (-q11EdgeS000G001082F00AtanDown ^ 2) 5 1 = q11EdgeS000G001082F00AtanH5 := by
  have hBridge1 : q11EdgeS000G001082F00AtanDown = N3.frac (498346253) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (498346253 : Int) * (498346253 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (248348987879140009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G001082F00AtanDown * q11EdgeS000G001082F00AtanDown) = N3.frac (248348987879140009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F00AtanDown ^ 2) = (q11EdgeS000G001082F00AtanDown * q11EdgeS000G001082F00AtanDown) := pow_two q11EdgeS000G001082F00AtanDown
  have hBridge8 : (q11EdgeS000G001082F00AtanDown ^ 2) = N3.frac (248348987879140009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082F00AtanDown ^ 2)) = N3.frac (-248348987879140009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (248348987879140009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-248348987879140009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G001082F00AtanDown ^ 2)) * q11EdgeS000G001082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G001082F00AtanDown ^ 2)) * q11EdgeS000G001082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G001082F00AtanDown ^ 2)) * q11EdgeS000G001082F00AtanH6)) = q11EdgeS000G001082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082F00AtanDown ^ 2) 5 0 q11EdgeS000G001082F00AtanH6 q11EdgeS000G001082F00AtanH5 q11EdgeS000G001082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1969cf79c784de27 : q11EdgeS000G001082F00AtanH4 = N3.frac (3324543768799339318181903) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G001082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F00AtanH4_exact : hsum (-q11EdgeS000G001082F00AtanDown ^ 2) 4 2 = q11EdgeS000G001082F00AtanH4 := by
  have hBridge1 : q11EdgeS000G001082F00AtanDown = N3.frac (498346253) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (498346253 : Int) * (498346253 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (248348987879140009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G001082F00AtanDown * q11EdgeS000G001082F00AtanDown) = N3.frac (248348987879140009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F00AtanDown ^ 2) = (q11EdgeS000G001082F00AtanDown * q11EdgeS000G001082F00AtanDown) := pow_two q11EdgeS000G001082F00AtanDown
  have hBridge8 : (q11EdgeS000G001082F00AtanDown ^ 2) = N3.frac (248348987879140009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082F00AtanDown ^ 2)) = N3.frac (-248348987879140009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (248348987879140009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082F00AtanH4 = N3.frac (3324543768799339318181903) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1969cf79c784de27
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-248348987879140009 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-248348987879140009 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G001082F00AtanDown ^ 2)) * q11EdgeS000G001082F00AtanH5) = N3.frac (-248348987879140009) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-248348987879140009 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324543768799339318181903 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G001082F00AtanDown ^ 2)) * q11EdgeS000G001082F00AtanH5)) = N3.frac (3324543768799339318181903) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324543768799339318181903 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324543768799339318181903 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G001082F00AtanDown ^ 2)) * q11EdgeS000G001082F00AtanH5)) = q11EdgeS000G001082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082F00AtanDown ^ 2) 4 1 q11EdgeS000G001082F00AtanH5 q11EdgeS000G001082F00AtanH4 q11EdgeS000G001082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3eb277eb982f9b6e : q11EdgeS000G001082F00AtanH3 = N3.frac (9043035601455400817862346562192347044849613209775) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G001082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F00AtanH3_exact : hsum (-q11EdgeS000G001082F00AtanDown ^ 2) 3 3 = q11EdgeS000G001082F00AtanH3 := by
  have hBridge1 : q11EdgeS000G001082F00AtanDown = N3.frac (498346253) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (498346253 : Int) * (498346253 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (248348987879140009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G001082F00AtanDown * q11EdgeS000G001082F00AtanDown) = N3.frac (248348987879140009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F00AtanDown ^ 2) = (q11EdgeS000G001082F00AtanDown * q11EdgeS000G001082F00AtanDown) := pow_two q11EdgeS000G001082F00AtanDown
  have hBridge8 : (q11EdgeS000G001082F00AtanDown ^ 2) = N3.frac (248348987879140009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082F00AtanDown ^ 2)) = N3.frac (-248348987879140009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (248348987879140009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082F00AtanH3 = N3.frac (9043035601455400817862346562192347044849613209775) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3eb277eb982f9b6e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082F00AtanH4 = N3.frac (3324543768799339318181903) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1969cf79c784de27
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-248348987879140009 : Int) * (3324543768799339318181903 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-825647080141217564762891379162753067057127 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082F00AtanDown ^ 2)) * q11EdgeS000G001082F00AtanH4) = N3.frac (-825647080141217564762891379162753067057127) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-825647080141217564762891379162753067057127 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9043035601455400817862346562192347044849613209775 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G001082F00AtanDown ^ 2)) * q11EdgeS000G001082F00AtanH4)) = N3.frac (9043035601455400817862346562192347044849613209775) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9043035601455400817862346562192347044849613209775 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9043035601455400817862346562192347044849613209775 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G001082F00AtanDown ^ 2)) * q11EdgeS000G001082F00AtanH4)) = q11EdgeS000G001082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082F00AtanDown ^ 2) 3 2 q11EdgeS000G001082F00AtanH4 q11EdgeS000G001082F00AtanH3 q11EdgeS000G001082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5913227c3c92b9f6 : q11EdgeS000G001082F00AtanH2 = N3.frac (19131629644159747936374549020698103166631448132136067882649973082809708637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G001082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F00AtanH2_exact : hsum (-q11EdgeS000G001082F00AtanDown ^ 2) 2 4 = q11EdgeS000G001082F00AtanH2 := by
  have hBridge1 : q11EdgeS000G001082F00AtanDown = N3.frac (498346253) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (498346253 : Int) * (498346253 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (248348987879140009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G001082F00AtanDown * q11EdgeS000G001082F00AtanDown) = N3.frac (248348987879140009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F00AtanDown ^ 2) = (q11EdgeS000G001082F00AtanDown * q11EdgeS000G001082F00AtanDown) := pow_two q11EdgeS000G001082F00AtanDown
  have hBridge8 : (q11EdgeS000G001082F00AtanDown ^ 2) = N3.frac (248348987879140009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082F00AtanDown ^ 2)) = N3.frac (-248348987879140009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (248348987879140009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082F00AtanH2 = N3.frac (19131629644159747936374549020698103166631448132136067882649973082809708637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5913227c3c92b9f6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082F00AtanH3 = N3.frac (9043035601455400817862346562192347044849613209775) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3eb277eb982f9b6e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-248348987879140009 : Int) * (9043035601455400817862346562192347044849613209775 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-2245828738976478918845906762277512605187744048729652108813112387975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082F00AtanDown ^ 2)) * q11EdgeS000G001082F00AtanH3) = N3.frac (-2245828738976478918845906762277512605187744048729652108813112387975) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-2245828738976478918845906762277512605187744048729652108813112387975 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19131629644159747936374549020698103166631448132136067882649973082809708637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G001082F00AtanDown ^ 2)) * q11EdgeS000G001082F00AtanH3)) = N3.frac (19131629644159747936374549020698103166631448132136067882649973082809708637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19131629644159747936374549020698103166631448132136067882649973082809708637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19131629644159747936374549020698103166631448132136067882649973082809708637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G001082F00AtanDown ^ 2)) * q11EdgeS000G001082F00AtanH3)) = q11EdgeS000G001082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082F00AtanDown ^ 2) 2 3 q11EdgeS000G001082F00AtanH3 q11EdgeS000G001082F00AtanH2 q11EdgeS000G001082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2c7614d9a6fa3f0c : q11EdgeS000G001082F00AtanH1 = N3.frac (9636968008400434930180740613154858860286763112342354335075088740550057132857840721363195558613147) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G001082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F00AtanH1_exact : hsum (-q11EdgeS000G001082F00AtanDown ^ 2) 1 5 = q11EdgeS000G001082F00AtanH1 := by
  have hBridge1 : q11EdgeS000G001082F00AtanDown = N3.frac (498346253) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (498346253 : Int) * (498346253 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (248348987879140009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G001082F00AtanDown * q11EdgeS000G001082F00AtanDown) = N3.frac (248348987879140009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F00AtanDown ^ 2) = (q11EdgeS000G001082F00AtanDown * q11EdgeS000G001082F00AtanDown) := pow_two q11EdgeS000G001082F00AtanDown
  have hBridge8 : (q11EdgeS000G001082F00AtanDown ^ 2) = N3.frac (248348987879140009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082F00AtanDown ^ 2)) = N3.frac (-248348987879140009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (248348987879140009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082F00AtanH1 = N3.frac (9636968008400434930180740613154858860286763112342354335075088740550057132857840721363195558613147) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2c7614d9a6fa3f0c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082F00AtanH2 = N3.frac (19131629644159747936374549020698103166631448132136067882649973082809708637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5913227c3c92b9f6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-248348987879140009 : Int) * (19131629644159747936374549020698103166631448132136067882649973082809708637 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-4751320858605624923725227300094268407681883950154334415388491598270566533635185715419557733 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082F00AtanDown ^ 2)) * q11EdgeS000G001082F00AtanH2) = N3.frac (-4751320858605624923725227300094268407681883950154334415388491598270566533635185715419557733) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-4751320858605624923725227300094268407681883950154334415388491598270566533635185715419557733 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9636968008400434930180740613154858860286763112342354335075088740550057132857840721363195558613147 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G001082F00AtanDown ^ 2)) * q11EdgeS000G001082F00AtanH2)) = N3.frac (9636968008400434930180740613154858860286763112342354335075088740550057132857840721363195558613147) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9636968008400434930180740613154858860286763112342354335075088740550057132857840721363195558613147 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9636968008400434930180740613154858860286763112342354335075088740550057132857840721363195558613147 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G001082F00AtanDown ^ 2)) * q11EdgeS000G001082F00AtanH2)) = q11EdgeS000G001082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082F00AtanDown ^ 2) 1 4 q11EdgeS000G001082F00AtanH2 q11EdgeS000G001082F00AtanH1 q11EdgeS000G001082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_21219fb9fc7d061c : q11EdgeS000G001082F00AtanH0 = N3.frac (8737786500781188600215353024934749487635736624798132167658652068843272390232178644842176795628115328224859823119358417837) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G001082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F00AtanH0_exact : hsum (-q11EdgeS000G001082F00AtanDown ^ 2) 0 6 = q11EdgeS000G001082F00AtanH0 := by
  have hBridge1 : q11EdgeS000G001082F00AtanDown = N3.frac (498346253) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (498346253 : Int) * (498346253 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (248348987879140009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G001082F00AtanDown * q11EdgeS000G001082F00AtanDown) = N3.frac (248348987879140009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082F00AtanDown ^ 2) = (q11EdgeS000G001082F00AtanDown * q11EdgeS000G001082F00AtanDown) := pow_two q11EdgeS000G001082F00AtanDown
  have hBridge8 : (q11EdgeS000G001082F00AtanDown ^ 2) = N3.frac (248348987879140009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082F00AtanDown ^ 2)) = N3.frac (-248348987879140009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (248348987879140009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082F00AtanH0 = N3.frac (8737786500781188600215353024934749487635736624798132167658652068843272390232178644842176795628115328224859823119358417837) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_21219fb9fc7d061c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082F00AtanH1 = N3.frac (9636968008400434930180740613154858860286763112342354335075088740550057132857840721363195558613147) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2c7614d9a6fa3f0c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-248348987879140009 : Int) * (9636968008400434930180740613154858860286763112342354335075088740550057132857840721363195558613147 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-2393331251109899646907673098309778746355820285285425561476482258869815042780345050889055163564280418000011081098323 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082F00AtanDown ^ 2)) * q11EdgeS000G001082F00AtanH1) = N3.frac (-2393331251109899646907673098309778746355820285285425561476482258869815042780345050889055163564280418000011081098323) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-2393331251109899646907673098309778746355820285285425561476482258869815042780345050889055163564280418000011081098323 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737786500781188600215353024934749487635736624798132167658652068843272390232178644842176795628115328224859823119358417837 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G001082F00AtanDown ^ 2)) * q11EdgeS000G001082F00AtanH1)) = N3.frac (8737786500781188600215353024934749487635736624798132167658652068843272390232178644842176795628115328224859823119358417837) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737786500781188600215353024934749487635736624798132167658652068843272390232178644842176795628115328224859823119358417837 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737786500781188600215353024934749487635736624798132167658652068843272390232178644842176795628115328224859823119358417837 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G001082F00AtanDown ^ 2)) * q11EdgeS000G001082F00AtanH1)) = q11EdgeS000G001082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082F00AtanDown ^ 2) 0 5 q11EdgeS000G001082F00AtanH1 q11EdgeS000G001082F00AtanH0 q11EdgeS000G001082F00AtanH1_exact hBridge33
theorem q11EdgeS000G001082F00AtanP0_exact : (q11EdgeS000G001082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G001082F00AtanP0 := by
  have hBridge1 : q11EdgeS000G001082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G001082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d3532821c8279fe8 : q11EdgeS000G001082F00AtanP1 = N3.frac (248348987879140009) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G001082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F00AtanP1_exact : (q11EdgeS000G001082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G001082F00AtanP1 := by
  have hBridge1 : q11EdgeS000G001082F00AtanP1 = N3.frac (248348987879140009) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d3532821c8279fe8
  have hBridge2 : q11EdgeS000G001082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G001082F00AtanDown = N3.frac (498346253) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (498346253 : Int) * (498346253 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (248348987879140009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G001082F00AtanDown * q11EdgeS000G001082F00AtanDown) = N3.frac (248348987879140009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082F00AtanDown ^ 2) = (q11EdgeS000G001082F00AtanDown * q11EdgeS000G001082F00AtanDown) := pow_two q11EdgeS000G001082F00AtanDown
  have hBridge10 : (q11EdgeS000G001082F00AtanDown ^ 2) = N3.frac (248348987879140009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (248348987879140009 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (248348987879140009 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082F00AtanP0 * (q11EdgeS000G001082F00AtanDown ^ 2)) = N3.frac (248348987879140009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (248348987879140009 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (248348987879140009 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082F00AtanP0 * (q11EdgeS000G001082F00AtanDown ^ 2)) = q11EdgeS000G001082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082F00AtanDown ^ 2) 0 q11EdgeS000G001082F00AtanP0 q11EdgeS000G001082F00AtanP1 q11EdgeS000G001082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_63f71b9cfc83d9fc : q11EdgeS000G001082F00AtanP2 = N3.frac (61677219780593231105528921424520081) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G001082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F00AtanP2_exact : (q11EdgeS000G001082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G001082F00AtanP2 := by
  have hBridge1 : q11EdgeS000G001082F00AtanP2 = N3.frac (61677219780593231105528921424520081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_63f71b9cfc83d9fc
  have hBridge2 : q11EdgeS000G001082F00AtanP1 = N3.frac (248348987879140009) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d3532821c8279fe8
  have hBridge3 : q11EdgeS000G001082F00AtanDown = N3.frac (498346253) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (498346253 : Int) * (498346253 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (248348987879140009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G001082F00AtanDown * q11EdgeS000G001082F00AtanDown) = N3.frac (248348987879140009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082F00AtanDown ^ 2) = (q11EdgeS000G001082F00AtanDown * q11EdgeS000G001082F00AtanDown) := pow_two q11EdgeS000G001082F00AtanDown
  have hBridge10 : (q11EdgeS000G001082F00AtanDown ^ 2) = N3.frac (248348987879140009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (248348987879140009 : Int) * (248348987879140009 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (61677219780593231105528921424520081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082F00AtanP1 * (q11EdgeS000G001082F00AtanDown ^ 2)) = N3.frac (61677219780593231105528921424520081) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (61677219780593231105528921424520081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (61677219780593231105528921424520081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082F00AtanP1 * (q11EdgeS000G001082F00AtanDown ^ 2)) = q11EdgeS000G001082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082F00AtanDown ^ 2) 1 q11EdgeS000G001082F00AtanP1 q11EdgeS000G001082F00AtanP2 q11EdgeS000G001082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d139c8eea88137a8 : q11EdgeS000G001082F00AtanP3 = N3.frac (15317475107709602757120708954435935008420823831020729) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G001082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F00AtanP3_exact : (q11EdgeS000G001082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G001082F00AtanP3 := by
  have hBridge1 : q11EdgeS000G001082F00AtanP3 = N3.frac (15317475107709602757120708954435935008420823831020729) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d139c8eea88137a8
  have hBridge2 : q11EdgeS000G001082F00AtanP2 = N3.frac (61677219780593231105528921424520081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_63f71b9cfc83d9fc
  have hBridge3 : q11EdgeS000G001082F00AtanDown = N3.frac (498346253) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (498346253 : Int) * (498346253 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (248348987879140009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G001082F00AtanDown * q11EdgeS000G001082F00AtanDown) = N3.frac (248348987879140009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082F00AtanDown ^ 2) = (q11EdgeS000G001082F00AtanDown * q11EdgeS000G001082F00AtanDown) := pow_two q11EdgeS000G001082F00AtanDown
  have hBridge10 : (q11EdgeS000G001082F00AtanDown ^ 2) = N3.frac (248348987879140009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (61677219780593231105528921424520081 : Int) * (248348987879140009 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (15317475107709602757120708954435935008420823831020729 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082F00AtanP2 * (q11EdgeS000G001082F00AtanDown ^ 2)) = N3.frac (15317475107709602757120708954435935008420823831020729) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15317475107709602757120708954435935008420823831020729 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (15317475107709602757120708954435935008420823831020729 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082F00AtanP2 * (q11EdgeS000G001082F00AtanDown ^ 2)) = q11EdgeS000G001082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082F00AtanDown ^ 2) 2 q11EdgeS000G001082F00AtanP2 q11EdgeS000G001082F00AtanP3 q11EdgeS000G001082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d22cbb7784363754 : q11EdgeS000G001082F00AtanP4 = N3.frac (3804079439863600938952431242837518500028336561365955361742501172246561) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G001082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F00AtanP4_exact : (q11EdgeS000G001082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G001082F00AtanP4 := by
  have hBridge1 : q11EdgeS000G001082F00AtanP4 = N3.frac (3804079439863600938952431242837518500028336561365955361742501172246561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d22cbb7784363754
  have hBridge2 : q11EdgeS000G001082F00AtanP3 = N3.frac (15317475107709602757120708954435935008420823831020729) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d139c8eea88137a8
  have hBridge3 : q11EdgeS000G001082F00AtanDown = N3.frac (498346253) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (498346253 : Int) * (498346253 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (248348987879140009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G001082F00AtanDown * q11EdgeS000G001082F00AtanDown) = N3.frac (248348987879140009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082F00AtanDown ^ 2) = (q11EdgeS000G001082F00AtanDown * q11EdgeS000G001082F00AtanDown) := pow_two q11EdgeS000G001082F00AtanDown
  have hBridge10 : (q11EdgeS000G001082F00AtanDown ^ 2) = N3.frac (248348987879140009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15317475107709602757120708954435935008420823831020729 : Int) * (248348987879140009 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (3804079439863600938952431242837518500028336561365955361742501172246561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082F00AtanP3 * (q11EdgeS000G001082F00AtanDown ^ 2)) = N3.frac (3804079439863600938952431242837518500028336561365955361742501172246561) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3804079439863600938952431242837518500028336561365955361742501172246561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (3804079439863600938952431242837518500028336561365955361742501172246561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082F00AtanP3 * (q11EdgeS000G001082F00AtanDown ^ 2)) = q11EdgeS000G001082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082F00AtanDown ^ 2) 3 q11EdgeS000G001082F00AtanP3 q11EdgeS000G001082F00AtanP4 q11EdgeS000G001082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b3a88f803b29b6a8 : q11EdgeS000G001082F00AtanP5 = N3.frac (944739278701971144359486228588897578475854055962876655190263769989646674835059187759049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G001082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F00AtanP5_exact : (q11EdgeS000G001082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G001082F00AtanP5 := by
  have hBridge1 : q11EdgeS000G001082F00AtanP5 = N3.frac (944739278701971144359486228588897578475854055962876655190263769989646674835059187759049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b3a88f803b29b6a8
  have hBridge2 : q11EdgeS000G001082F00AtanP4 = N3.frac (3804079439863600938952431242837518500028336561365955361742501172246561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d22cbb7784363754
  have hBridge3 : q11EdgeS000G001082F00AtanDown = N3.frac (498346253) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (498346253 : Int) * (498346253 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (248348987879140009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G001082F00AtanDown * q11EdgeS000G001082F00AtanDown) = N3.frac (248348987879140009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082F00AtanDown ^ 2) = (q11EdgeS000G001082F00AtanDown * q11EdgeS000G001082F00AtanDown) := pow_two q11EdgeS000G001082F00AtanDown
  have hBridge10 : (q11EdgeS000G001082F00AtanDown ^ 2) = N3.frac (248348987879140009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3804079439863600938952431242837518500028336561365955361742501172246561 : Int) * (248348987879140009 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (944739278701971144359486228588897578475854055962876655190263769989646674835059187759049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082F00AtanP4 * (q11EdgeS000G001082F00AtanDown ^ 2)) = N3.frac (944739278701971144359486228588897578475854055962876655190263769989646674835059187759049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (944739278701971144359486228588897578475854055962876655190263769989646674835059187759049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (944739278701971144359486228588897578475854055962876655190263769989646674835059187759049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082F00AtanP4 * (q11EdgeS000G001082F00AtanDown ^ 2)) = q11EdgeS000G001082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082F00AtanDown ^ 2) 4 q11EdgeS000G001082F00AtanP4 q11EdgeS000G001082F00AtanP5 q11EdgeS000G001082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8667c1561aa0dae7 : q11EdgeS000G001082F00AtanP6 = N3.frac (234625043675303306585613588880442175298250833199562267964340185849588139644277248986316627075386027691441) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G001082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F00AtanP6_exact : (q11EdgeS000G001082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G001082F00AtanP6 := by
  have hBridge1 : q11EdgeS000G001082F00AtanP6 = N3.frac (234625043675303306585613588880442175298250833199562267964340185849588139644277248986316627075386027691441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8667c1561aa0dae7
  have hBridge2 : q11EdgeS000G001082F00AtanP5 = N3.frac (944739278701971144359486228588897578475854055962876655190263769989646674835059187759049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b3a88f803b29b6a8
  have hBridge3 : q11EdgeS000G001082F00AtanDown = N3.frac (498346253) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (498346253 : Int) * (498346253 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (248348987879140009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G001082F00AtanDown * q11EdgeS000G001082F00AtanDown) = N3.frac (248348987879140009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082F00AtanDown ^ 2) = (q11EdgeS000G001082F00AtanDown * q11EdgeS000G001082F00AtanDown) := pow_two q11EdgeS000G001082F00AtanDown
  have hBridge10 : (q11EdgeS000G001082F00AtanDown ^ 2) = N3.frac (248348987879140009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (944739278701971144359486228588897578475854055962876655190263769989646674835059187759049 : Int) * (248348987879140009 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (234625043675303306585613588880442175298250833199562267964340185849588139644277248986316627075386027691441 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082F00AtanP5 * (q11EdgeS000G001082F00AtanDown ^ 2)) = N3.frac (234625043675303306585613588880442175298250833199562267964340185849588139644277248986316627075386027691441) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (234625043675303306585613588880442175298250833199562267964340185849588139644277248986316627075386027691441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (234625043675303306585613588880442175298250833199562267964340185849588139644277248986316627075386027691441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082F00AtanP5 * (q11EdgeS000G001082F00AtanDown ^ 2)) = q11EdgeS000G001082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082F00AtanDown ^ 2) 5 q11EdgeS000G001082F00AtanP5 q11EdgeS000G001082F00AtanP6 q11EdgeS000G001082F00AtanP5_exact hBridge19
def q11EdgeS000G001082F00AtanSeries : QI := ⟨((17108645998605535191817296074413721755154409527570395590154901201024768971099170042946406377132848055038045866318695756717058851884919819603645626904872347 : Rat) / (45045 * 2 ^ 507)), ((17108646015770960417523334900412750957140621225685859001398283909197498971458039946374536831257719683099467399228692543298157360775118738678412069028624997 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G001082F00AtanShifted : QI := ⟨((17108645998605535191817296074413721755154409527570395590154901201024768971099170042946406377132848055038045866318695756717058851884919819603645626904872347 : Rat) / (45045 * 2 ^ 507)), ((17108646015770960417523334900412750957140621225685859001398283909197498971458039946374536831257719683099467399228692543298157360775118738678412069028624997 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G001082F00AtanPositive : QI := ⟨((565136885956071188162763147521348901251078288662093737317942869076380776565264894016125508808605157665631234548149552694354920166543616550110138245841951437123502679007471 : Rat) / (859165191650390625 * 2 ^ 507)), ((565136885956398592667922028937343837697157971104377729205048172133577184573905465230725079129572182534327070393535199944573360805052733727962488268875737704771356481806097 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G001082F00AtanValue : QI := ⟨((215764016743 : Rat) / 137438953472), ((863056066973 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_9f24d2e963878dd6 : q11EdgeS000G001082F00AtanSeries.lo = N3.frac (17108645998605535191817296074413721755154409527570395590154901201024768971099170042946406377132848055038045866318695756717058851884919819603645626904872347) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G001082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_475781ccbcb7a66b : q11EdgeS000G001082F00AtanSeries.hi = N3.frac (17108646015770960417523334900412750957140621225685859001398283909197498971458039946374536831257719683099467399228692543298157360775118738678412069028624997) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G001082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F00AtanSeries_exact : atser q11EdgeS000G001082F00AtanRatio = q11EdgeS000G001082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G001082F00AtanRatio q11EdgeS000G001082F00AtanDown q11EdgeS000G001082F00AtanUp q11EdgeS000G001082F00AtanH0 q11EdgeS000G001082F00AtanP6 q11EdgeS000G001082F00AtanSeries
    q11EdgeS000G001082F00AtanDown_exact q11EdgeS000G001082F00AtanUp_exact q11EdgeS000G001082F00AtanH0_exact q11EdgeS000G001082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082F00AtanDown = N3.frac (498346253) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G001082F00AtanUp = N3.frac (996692507) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G001082F00AtanH0 = N3.frac (8737786500781188600215353024934749487635736624798132167658652068843272390232178644842176795628115328224859823119358417837) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_21219fb9fc7d061c
  have hBridge7 : q11EdgeS000G001082F00AtanP6 = N3.frac (234625043675303306585613588880442175298250833199562267964340185849588139644277248986316627075386027691441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8667c1561aa0dae7
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (498346253 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 498346253 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G001082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (498346253 : Int) * (8737786500781188600215353024934749487635736624798132167658652068843272390232178644842176795628115328224859823119358417837 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (4354443162178286911803636173048447976656939175863016047151457041538742839930560027683716582464818055272724034301775039293077314761 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G001082F00AtanDown * q11EdgeS000G001082F00AtanH0) = N3.frac (4354443162178286911803636173048447976656939175863016047151457041538742839930560027683716582464818055272724034301775039293077314761) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (498346253 : Int) * (234625043675303306585613588880442175298250833199562267964340185849588139644277248986316627075386027691441 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (116924511375548751475450755724450823043052460179129857480210869235465870984966319925478939374616975428583862520573 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G001082F00AtanDown * q11EdgeS000G001082F00AtanP6) = N3.frac (116924511375548751475450755724450823043052460179129857480210869235465870984966319925478939374616975428583862520573) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (116924511375548751475450755724450823043052460179129857480210869235465870984966319925478939374616975428583862520573 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (116924511375548751475450755724450823043052460179129857480210869235465870984966319925478939374616975428583862520573 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G001082F00AtanDown * q11EdgeS000G001082F00AtanP6) / (13 : Rat)) = N3.frac (116924511375548751475450755724450823043052460179129857480210869235465870984966319925478939374616975428583862520573) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((4354443162178286911803636173048447976656939175863016047151457041538742839930560027683716582464818055272724034301775039293077314761 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (116924511375548751475450755724450823043052460179129857480210869235465870984966319925478939374616975428583862520573 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (17108645998605535191817296074413721755154409527570395590154901201024768971099170042946406377132848055038045866318695756717058851884919819603645626904872347 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G001082F00AtanDown * q11EdgeS000G001082F00AtanH0) - ((q11EdgeS000G001082F00AtanDown * q11EdgeS000G001082F00AtanP6) / (13 : Rat))) = N3.frac (17108645998605535191817296074413721755154409527570395590154901201024768971099170042946406377132848055038045866318695756717058851884919819603645626904872347) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((4354443162178286911803636173048447976656939175863016047151457041538742839930560027683716582464818055272724034301775039293077314761 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (116924511375548751475450755724450823043052460179129857480210869235465870984966319925478939374616975428583862520573 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (17108645998605535191817296074413721755964696391402948437879774938195213174787523591987776289470709378839824352244512353800627901751015459323731794172443237 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G001082F00AtanDown * q11EdgeS000G001082F00AtanH0) + ((q11EdgeS000G001082F00AtanDown * q11EdgeS000G001082F00AtanP6) / (13 : Rat))) = N3.frac (17108645998605535191817296074413721755964696391402948437879774938195213174787523591987776289470709378839824352244512353800627901751015459323731794172443237) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((996692507 : Int) * 549755813888 - (498346253 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G001082F00AtanUp - q11EdgeS000G001082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((17108645998605535191817296074413721755964696391402948437879774938195213174787523591987776289470709378839824352244512353800627901751015459323731794172443237 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (17108646015770960417523334900412750957140621225685859001398283909197498971458039946374536831257719683099467399228692543298157360775118738678412069028624997 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G001082F00AtanDown * q11EdgeS000G001082F00AtanH0) + ((q11EdgeS000G001082F00AtanDown * q11EdgeS000G001082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G001082F00AtanUp - q11EdgeS000G001082F00AtanDown)) = N3.frac (17108646015770960417523334900412750957140621225685859001398283909197498971458039946374536831257719683099467399228692543298157360775118738678412069028624997) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G001082F00AtanSeries.lo = N3.frac (17108645998605535191817296074413721755154409527570395590154901201024768971099170042946406377132848055038045866318695756717058851884919819603645626904872347) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9f24d2e963878dd6
  have hBridge52 : q11EdgeS000G001082F00AtanSeries.hi = N3.frac (17108646015770960417523334900412750957140621225685859001398283909197498971458039946374536831257719683099467399228692543298157360775118738678412069028624997) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_475781ccbcb7a66b
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (17108645998605535191817296074413721755154409527570395590154901201024768971099170042946406377132848055038045866318695756717058851884919819603645626904872347 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (17108645998605535191817296074413721755154409527570395590154901201024768971099170042946406377132848055038045866318695756717058851884919819603645626904872347 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G001082F00AtanDown * q11EdgeS000G001082F00AtanH0) - ((q11EdgeS000G001082F00AtanDown * q11EdgeS000G001082F00AtanP6) / (13 : Rat))) = q11EdgeS000G001082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (17108646015770960417523334900412750957140621225685859001398283909197498971458039946374536831257719683099467399228692543298157360775118738678412069028624997 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (17108646015770960417523334900412750957140621225685859001398283909197498971458039946374536831257719683099467399228692543298157360775118738678412069028624997 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G001082F00AtanDown * q11EdgeS000G001082F00AtanH0) + ((q11EdgeS000G001082F00AtanDown * q11EdgeS000G001082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G001082F00AtanUp - q11EdgeS000G001082F00AtanDown)) = q11EdgeS000G001082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_63d2f73cae25125a : q11EdgeS000G001082F00AtanShifted.lo = N3.frac (17108645998605535191817296074413721755154409527570395590154901201024768971099170042946406377132848055038045866318695756717058851884919819603645626904872347) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G001082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5dc76a8beff07d18 : q11EdgeS000G001082F00AtanShifted.hi = N3.frac (17108646015770960417523334900412750957140621225685859001398283909197498971458039946374536831257719683099467399228692543298157360775118738678412069028624997) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G001082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F00AtanShifted_exact : atanS q11EdgeS000G001082F00AtanReduced = q11EdgeS000G001082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G001082F00AtanReduced q11EdgeS000G001082F00AtanRatio q11EdgeS000G001082F00AtanIndex q11EdgeS000G001082F00AtanSeries q11EdgeS000G001082F00AtanShifted
    q11EdgeS000G001082F00AtanIndex_exact q11EdgeS000G001082F00AtanRatio_exact q11EdgeS000G001082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082F00AtanSeries.lo = N3.frac (17108645998605535191817296074413721755154409527570395590154901201024768971099170042946406377132848055038045866318695756717058851884919819603645626904872347) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9f24d2e963878dd6
  have hBridge5 : q11EdgeS000G001082F00AtanSeries.hi = N3.frac (17108646015770960417523334900412750957140621225685859001398283909197498971458039946374536831257719683099467399228692543298157360775118738678412069028624997) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_475781ccbcb7a66b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (17108645998605535191817296074413721755154409527570395590154901201024768971099170042946406377132848055038045866318695756717058851884919819603645626904872347 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (17108645998605535191817296074413721755154409527570395590154901201024768971099170042946406377132848055038045866318695756717058851884919819603645626904872347 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G001082F00AtanSeries.lo) = N3.frac (17108645998605535191817296074413721755154409527570395590154901201024768971099170042946406377132848055038045866318695756717058851884919819603645626904872347) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (17108646015770960417523334900412750957140621225685859001398283909197498971458039946374536831257719683099467399228692543298157360775118738678412069028624997 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (17108646015770960417523334900412750957140621225685859001398283909197498971458039946374536831257719683099467399228692543298157360775118738678412069028624997 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G001082F00AtanSeries.hi) = N3.frac (17108646015770960417523334900412750957140621225685859001398283909197498971458039946374536831257719683099467399228692543298157360775118738678412069028624997) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G001082F00AtanShifted.lo = N3.frac (17108645998605535191817296074413721755154409527570395590154901201024768971099170042946406377132848055038045866318695756717058851884919819603645626904872347) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_63d2f73cae25125a
  have hBridge17 : q11EdgeS000G001082F00AtanShifted.hi = N3.frac (17108646015770960417523334900412750957140621225685859001398283909197498971458039946374536831257719683099467399228692543298157360775118738678412069028624997) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5dc76a8beff07d18
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (17108645998605535191817296074413721755154409527570395590154901201024768971099170042946406377132848055038045866318695756717058851884919819603645626904872347 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (17108645998605535191817296074413721755154409527570395590154901201024768971099170042946406377132848055038045866318695756717058851884919819603645626904872347 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G001082F00AtanSeries.lo) = q11EdgeS000G001082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (17108646015770960417523334900412750957140621225685859001398283909197498971458039946374536831257719683099467399228692543298157360775118738678412069028624997 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (17108646015770960417523334900412750957140621225685859001398283909197498971458039946374536831257719683099467399228692543298157360775118738678412069028624997 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G001082F00AtanSeries.hi) = q11EdgeS000G001082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G001082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_1d3986e12a15dfb7 : q11EdgeS000G001082F00AtanPositive.lo = N3.frac (565136885956071188162763147521348901251078288662093737317942869076380776565264894016125508808605157665631234548149552694354920166543616550110138245841951437123502679007471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G001082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_40c3d01a655c4225 : q11EdgeS000G001082F00AtanPositive.hi = N3.frac (565136885956398592667922028937343837697157971104377729205048172133577184573905465230725079129572182534327070393535199944573360805052733727962488268875737704771356481806097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G001082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082F00AtanPositive_exact : atanP q11EdgeS000G001082F00AtanMagnitude = q11EdgeS000G001082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G001082F00AtanMagnitude q11EdgeS000G001082F00AtanReduced q11EdgeS000G001082F00AtanShifted q11EdgeS000G001082F00AtanPositive
    q11EdgeS000G001082F00AtanReduced_exact q11EdgeS000G001082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082F00AtanMagnitude = N3.frac (3633000578751986326701) (3293266175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3293266175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3293266174999999999 rfl
  have hInt7 : (1 : Int) * 3293266175000000000 < (3633000578751986326701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3629707312576986326700 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G001082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G001082F00AtanShifted.lo = N3.frac (17108645998605535191817296074413721755154409527570395590154901201024768971099170042946406377132848055038045866318695756717058851884919819603645626904872347) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_63d2f73cae25125a
  have hBridge24 : q11EdgeS000G001082F00AtanShifted.hi = N3.frac (17108646015770960417523334900412750957140621225685859001398283909197498971458039946374536831257719683099467399228692543298157360775118738678412069028624997) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5dc76a8beff07d18
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (17108646015770960417523334900412750957140621225685859001398283909197498971458039946374536831257719683099467399228692543298157360775118738678412069028624997 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (565136885956071188162763147521348901251078288662093737317942869076380776565264894016125508808605157665631234548149552694354920166543616550110138245841951437123502679007471 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G001082F00AtanShifted.hi) = N3.frac (565136885956071188162763147521348901251078288662093737317942869076380776565264894016125508808605157665631234548149552694354920166543616550110138245841951437123502679007471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (17108645998605535191817296074413721755154409527570395590154901201024768971099170042946406377132848055038045866318695756717058851884919819603645626904872347 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (565136885956398592667922028937343837697157971104377729205048172133577184573905465230725079129572182534327070393535199944573360805052733727962488268875737704771356481806097 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G001082F00AtanShifted.lo) = N3.frac (565136885956398592667922028937343837697157971104377729205048172133577184573905465230725079129572182534327070393535199944573360805052733727962488268875737704771356481806097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G001082F00AtanPositive.lo = N3.frac (565136885956071188162763147521348901251078288662093737317942869076380776565264894016125508808605157665631234548149552694354920166543616550110138245841951437123502679007471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1d3986e12a15dfb7
  have hBridge46 : q11EdgeS000G001082F00AtanPositive.hi = N3.frac (565136885956398592667922028937343837697157971104377729205048172133577184573905465230725079129572182534327070393535199944573360805052733727962488268875737704771356481806097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_40c3d01a655c4225
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (565136885956071188162763147521348901251078288662093737317942869076380776565264894016125508808605157665631234548149552694354920166543616550110138245841951437123502679007471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (565136885956071188162763147521348901251078288662093737317942869076380776565264894016125508808605157665631234548149552694354920166543616550110138245841951437123502679007471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G001082F00AtanShifted.hi) = q11EdgeS000G001082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (565136885956398592667922028937343837697157971104377729205048172133577184573905465230725079129572182534327070393535199944573360805052733727962488268875737704771356481806097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (565136885956398592667922028937343837697157971104377729205048172133577184573905465230725079129572182534327070393535199944573360805052733727962488268875737704771356481806097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G001082F00AtanShifted.lo) = q11EdgeS000G001082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G001082F00AtanValue_exact : atanI q11EdgeS000G001082F00AtanArgument = q11EdgeS000G001082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G001082F00AtanArgument q11EdgeS000G001082F00AtanMagnitude q11EdgeS000G001082F00AtanPositive q11EdgeS000G001082F00AtanValue
    q11EdgeS000G001082F00AtanMagnitude_exact q11EdgeS000G001082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082F00AtanArgument = N3.frac (3633000578751986326701) (3293266175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3293266175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3293266174999999999 rfl
  have hInt7 : (0 : Int) * 3293266175000000000 ≤ (3633000578751986326701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3633000578751986326701 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G001082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G001082F00AtanPositive.lo = N3.frac (565136885956071188162763147521348901251078288662093737317942869076380776565264894016125508808605157665631234548149552694354920166543616550110138245841951437123502679007471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1d3986e12a15dfb7
  have hBridge10 : q11EdgeS000G001082F00AtanPositive.hi = N3.frac (565136885956398592667922028937343837697157971104377729205048172133577184573905465230725079129572182534327070393535199944573360805052733727962488268875737704771356481806097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_40c3d01a655c4225
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1726112133944 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (565136885956071188162763147521348901251078288662093737317942869076380776565264894016125508808605157665631234548149552694354920166543616550110138245841951437123502679007471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 294578300237920739590709896559230898425237250341075759693465044041387026307133195924409781589352893645479407406471848546301324171748481120470922777816145742201263275114496 rfl
  have hInt13 : (565136885956071188162763147521348901251078288662093737317942869076380776565264894016125508808605157665631234548149552694354920166543616550110138245841951437123502679007471 : Int) * 1099511627776 < ((1726112133944 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 65406758191477967769505264313814032755423494199963921562088812589204640829215840512887340746634295707210267121179380454211838233303783357280990125659054257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G001082F00AtanPositive.lo) = N3.frac (1726112133944) 1099511627776 := root129_rdn_cert (1726112133944 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1726112133946 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (565136885956398592667922028937343837697157971104377729205048172133577184573905465230725079129572182534327070393535199944573360805052733727962488268875737704771356481806097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 294578302216959527434443110088926063161415596858365867577722987931432488249607139123744955052996840885651799433836657565376379803856886255508442860308287210190240871350271 rfl
  have hInt17 : (565136885956398592667922028937343837697157971104377729205048172133577184573905465230725079129572182534327070393535199944573360805052733727962488268875737704771356481806097 : Int) * 1099511627776 ≤ (1726112133946 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 65406756212439179925772050784118868019245147682673813677830868699159178886741897313552167282990348467037875093814571435136782601195378222243470043166912789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G001082F00AtanPositive.hi) = N3.frac (1726112133946) 1099511627776 := root129_rup_cert (1726112133946 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G001082F00AtanValue.lo = N3.frac (215764016743) (137438953472) := rfl
  have hBridge20 : q11EdgeS000G001082F00AtanValue.hi = N3.frac (863056066973) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1726112133944 : Int) * 137438953472 = (215764016743 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G001082F00AtanPositive.lo) = q11EdgeS000G001082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1726112133946 : Int) * 549755813888 = (863056066973 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G001082F00AtanPositive.hi) = q11EdgeS000G001082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G001082F00 : EV := ⟨⟨((218380572009 : Rat) / 1099511627776), ((218380572013 : Rat) / 1099511627776)⟩, ⟨((2346169683871 : Rat) / 2199023255552), ((2346169683873 : Rat) / 2199023255552)⟩, ⟨((215764016743 : Rat) / 137438953472), ((863056066973 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G001082F00AtU_exact : edge q11EdgeS000G001082F00U q11EdgeS000G001082Y = q11EdgeS000G001082F00 := by
  refine q11Edge082_exact q11EdgeS000G001082F00U q11EdgeS000G001082Y q11EdgeS000G001082F00LogArgument q11EdgeS000G001082F00AtanArgument q11EdgeS000G001082F00LogValue q11EdgeS000G001082F00AtanValue q11EdgeS000G001082F00
    q11EdgeS000G001082F00LogArgument_exact q11EdgeS000G001082F00AtanArgument_exact q11EdgeS000G001082F00LogValue_exact q11EdgeS000G001082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082F00U = N3.frac (3633000578751986326701) (1250001654522545245000) := rfl
  have hBridge5 : q11EdgeS000G001082Y = N3.frac (658653235000000) (250000330904509049) := rfl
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
  have hInt17 : 0 < (1250001654522545245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250001654522545244999 rfl
  have hInt18 : (0 : Int) * 1250001654522545245000 ≤ (3633000578751986326701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3633000578751986326701 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G001082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250000330904509049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250000330904509048 rfl
  have hInt22 : (0 : Int) * 250000330904509049 ≤ (658653235000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 658653235000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G001082F00LogValue.lo = N3.frac (2346169683871) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G001082F00LogValue.hi = N3.frac (2346169683873) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2346169683871 : Int) * (2199023255552 : Int) = (2346169683871 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F00LogValue.lo) = N3.frac (2346169683871) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2346169683873 : Int) * (2199023255552 : Int) = (2346169683873 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F00LogValue.hi) = N3.frac (2346169683873) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G001082F00AtanValue.lo = N3.frac (215764016743) (137438953472) := rfl
  have hBridge37 : q11EdgeS000G001082F00AtanValue.hi = N3.frac (863056066973) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2346169683871 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (147146428319 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F00LogValue.lo) - (1 : Rat)) = N3.frac (147146428319) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2748782707773553828841117450240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3633000578751986326701 : Int) * (147146428319 : Int) * (2748782707773553828841117450240000 : Int) = (534583059244214670500776812245619 : Int) * 1250001654522545245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G001082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F00LogValue.lo) - (1 : Rat))) = N3.frac (534583059244214670500776812245619) (2748782707773553828841117450240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (536871622612022232195530752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (658653235000000 : Int) * (215764016743 : Int) * (536871622612022232195530752 : Int) = (2220526056630798650078125 : Int) * 250000330904509049 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS000G001082Y * q11EdgeS000G001082F00AtanValue.lo) = N3.frac (2220526056630798650078125) (536871622612022232195530752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2748782707773553828841117450240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (536871622612022232195530752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2748782707773553828841117450240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((534583059244214670500776812245619 : Int) * 536871622612022232195530752 + (2220526056630798650078125 : Int) * 2748782707773553828841117450240000) * (2748782707773553828841117450240000 : Int) = (545952152654164359589176812245619 : Int) * 2748782707773553828841117450240000 * 536871622612022232195530752 := rfl
  have hBridge57 : ((q11EdgeS000G001082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082F00AtanValue.lo)) = N3.frac (545952152654164359589176812245619) (2748782707773553828841117450240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2346169683873 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (147146428321 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F00LogValue.hi) - (1 : Rat)) = N3.frac (147146428321) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2748782707773553828841117450240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3633000578751986326701 : Int) * (147146428321 : Int) * (2748782707773553828841117450240000 : Int) = (534583059251480671658280784899021 : Int) * 1250001654522545245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G001082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F00LogValue.hi) - (1 : Rat))) = N3.frac (534583059251480671658280784899021) (2748782707773553828841117450240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2147486490448088928782123008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (658653235000000 : Int) * (863056066973 : Int) * (2147486490448088928782123008 : Int) = (8882104226533486057109375 : Int) * 250000330904509049 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G001082Y * q11EdgeS000G001082F00AtanValue.hi) = N3.frac (8882104226533486057109375) (2147486490448088928782123008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2748782707773553828841117450240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2147486490448088928782123008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2748782707773553828841117450240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((534583059251480671658280784899021 : Int) * 2147486490448088928782123008 + (8882104226533486057109375 : Int) * 2748782707773553828841117450240000) * (2748782707773553828841117450240000 : Int) = (545952152661443533811380784899021 : Int) * 2748782707773553828841117450240000 * 2147486490448088928782123008 := rfl
  have hBridge77 : ((q11EdgeS000G001082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082F00AtanValue.hi)) = N3.frac (545952152661443533811380784899021) (2748782707773553828841117450240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2748782707773553828841117450240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (218380572009 : Int) * 2748782707773553828841117450240000 ≤ (545952152654164359589176812245619 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 554917811865081101892482282553344 rfl
  have hInt80 : (545952152654164359589176812245619 : Int) * 1099511627776 < ((218380572009 : Int)+1) * 2748782707773553828841117450240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2193864895908472726948635167686655 rfl
  have hBridge81 : (rdn ((q11EdgeS000G001082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082F00AtanValue.lo))) = N3.frac (218380572009) 1099511627776 := root129_rdn_cert (218380572009 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2748782707773553828841117450240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((218380572013 : Int)-1) * 2748782707773553828841117450240000 < (545952152661443533811380784899021 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312106386465008309804952815927295 rfl
  have hInt84 : (545952152661443533811380784899021 : Int) * 1099511627776 ≤ (218380572013 : Int) * 2748782707773553828841117450240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2436676321308545519036164634312704 rfl
  have hBridge85 : (rup ((q11EdgeS000G001082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082F00AtanValue.hi))) = N3.frac (218380572013) 1099511627776 := root129_rup_cert (218380572013 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G001082F00.g.lo = N3.frac (218380572009) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (218380572009 : Int) * 1099511627776 = (218380572009 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G001082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082F00AtanValue.lo))) = q11EdgeS000G001082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G001082F00.g.hi = N3.frac (218380572013) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (218380572013 : Int) * 1099511627776 = (218380572013 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G001082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082F00AtanValue.hi))) = q11EdgeS000G001082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G001082F00.l.lo = N3.frac (2346169683871) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2346169683871 : Int) * 2199023255552 = (2346169683871 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F00LogValue.lo) = q11EdgeS000G001082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G001082F00.l.hi = N3.frac (2346169683873) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2346169683873 : Int) * 2199023255552 = (2346169683873 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082F00LogValue.hi) = q11EdgeS000G001082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G001082F00.a.lo = N3.frac (215764016743) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (215764016743 : Int) * 137438953472 = (215764016743 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS000G001082F00AtanValue.lo = q11EdgeS000G001082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G001082F00.a.hi = N3.frac (863056066973) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (863056066973 : Int) * 549755813888 = (863056066973 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G001082F00AtanValue.hi = q11EdgeS000G001082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G001082F00_exact : edge (q11EdgeS000G001082X + frequencyEdge 0) q11EdgeS000G001082Y = q11EdgeS000G001082F00 := by
  rw [q11EdgeS000G001082F00U_exact]
  exact q11EdgeS000G001082F00AtU_exact

end Li2Lean.P0.Q11Data
end
