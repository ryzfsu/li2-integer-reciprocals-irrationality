/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G016.Coordinates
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
def q11EdgeS002G016082F02U : Rat := ((384321854030774180741 : Rat) / 78554548910875045000)
def q11EdgeS002G016082F02LogArgument : Rat := ((147879271660926682606098040328279735309081 : Rat) / 6170817154591059718602667603752025000000)
def q11EdgeS002G016082F02AtanArgument : Rat := ((384321854030774180741 : Rat) / 13265902731250000000)
theorem q11EdgeS002G016082F02U_exact : q11EdgeS002G016082X + frequencyEdge 2 = q11EdgeS002G016082F02U := by
  have hBridge1 : q11EdgeS002G016082X = N3.frac (187935481753586568241) (78554548910875045000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187935481753586568241 : Int) * 2 + (5 : Int) * 78554548910875045000) * (78554548910875045000 : Int) = (384321854030774180741 : Int) * 78554548910875045000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G016082X + frequencyEdge 2) = N3.frac (384321854030774180741) (78554548910875045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G016082F02U = N3.frac (384321854030774180741) (78554548910875045000) := rfl
  have hInt9 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (384321854030774180741 : Int) * 78554548910875045000 = (384321854030774180741 : Int) * 78554548910875045000 := rfl
  have hBridge12 : (q11EdgeS002G016082X + frequencyEdge 2) = q11EdgeS002G016082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G016082F02LogArgument_exact : q11EdgeS002G016082F02U ^ 2 + q11EdgeS002G016082Y ^ 2 = q11EdgeS002G016082F02LogArgument := by
  have hBridge1 : q11EdgeS002G016082F02U = N3.frac (384321854030774180741) (78554548910875045000) := rfl
  have hInt2 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (384321854030774180741 : Int) * (384321854030774180741 : Int) * (6170817154591059718602667603752025000000 : Int) = (147703287485651696396371477828279735309081 : Int) * 78554548910875045000 * 78554548910875045000 := rfl
  have hBridge6 : (q11EdgeS002G016082F02U * q11EdgeS002G016082F02U) = N3.frac (147703287485651696396371477828279735309081) (6170817154591059718602667603752025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F02U ^ 2) = (q11EdgeS002G016082F02U * q11EdgeS002G016082F02U) := pow_two q11EdgeS002G016082F02U
  have hBridge8 : (q11EdgeS002G016082F02U ^ 2) = N3.frac (147703287485651696396371477828279735309081) (6170817154591059718602667603752025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082Y = N3.frac (2653180546250000) (15710909782175009) := rfl
  have hInt10 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (246832686183642388744106704150081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2653180546250000 : Int) * (2653180546250000 : Int) * (246832686183642388744106704150081 : Int) = (7039367010999448389062500000000 : Int) * 15710909782175009 * 15710909782175009 := rfl
  have hBridge14 : (q11EdgeS002G016082Y * q11EdgeS002G016082Y) = N3.frac (7039367010999448389062500000000) (246832686183642388744106704150081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G016082Y ^ 2) = (q11EdgeS002G016082Y * q11EdgeS002G016082Y) := pow_two q11EdgeS002G016082Y
  have hBridge16 : (q11EdgeS002G016082Y ^ 2) = N3.frac (7039367010999448389062500000000) (246832686183642388744106704150081) := hBridge15.trans hBridge14
  have hInt17 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (246832686183642388744106704150081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((147703287485651696396371477828279735309081 : Int) * 246832686183642388744106704150081 + (7039367010999448389062500000000 : Int) * 6170817154591059718602667603752025000000) * (6170817154591059718602667603752025000000 : Int) = (147879271660926682606098040328279735309081 : Int) * 6170817154591059718602667603752025000000 * 246832686183642388744106704150081 := rfl
  have hBridge21 : ((q11EdgeS002G016082F02U ^ 2) + (q11EdgeS002G016082Y ^ 2)) = N3.frac (147879271660926682606098040328279735309081) (6170817154591059718602667603752025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G016082F02LogArgument = N3.frac (147879271660926682606098040328279735309081) (6170817154591059718602667603752025000000) := rfl
  have hInt23 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (147879271660926682606098040328279735309081 : Int) * 6170817154591059718602667603752025000000 = (147879271660926682606098040328279735309081 : Int) * 6170817154591059718602667603752025000000 := rfl
  have hBridge26 : ((q11EdgeS002G016082F02U ^ 2) + (q11EdgeS002G016082Y ^ 2)) = q11EdgeS002G016082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G016082F02AtanArgument_exact : q11EdgeS002G016082F02U / q11EdgeS002G016082Y = q11EdgeS002G016082F02AtanArgument := by
  have hBridge1 : q11EdgeS002G016082F02U = N3.frac (384321854030774180741) (78554548910875045000) := rfl
  have hBridge2 : q11EdgeS002G016082Y = N3.frac (2653180546250000) (15710909782175009) := rfl
  have hInt3 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2653180546250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (384321854030774180741 : Int) * 15710909782175009 * (13265902731250000000 : Int) = (384321854030774180741 : Int) * 78554548910875045000 * (2653180546250000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G016082F02U / q11EdgeS002G016082Y) = N3.frac (384321854030774180741) (13265902731250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G016082F02AtanArgument = N3.frac (384321854030774180741) (13265902731250000000) := rfl
  have hInt10 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (384321854030774180741 : Int) * 13265902731250000000 = (384321854030774180741 : Int) * 13265902731250000000 := rfl
  have hBridge13 : (q11EdgeS002G016082F02U / q11EdgeS002G016082Y) = q11EdgeS002G016082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G016082F02LogK : Int := 5
def q11EdgeS002G016082F02LogDown : Rat := ((823406844997 : Rat) / 1099511627776)
def q11EdgeS002G016082F02LogUp : Rat := ((411703422499 : Rat) / 549755813888)
def q11EdgeS002G016082F02LogY : Rat := ((-276104782779 : Rat) / 1922918472773)
theorem q11EdgeS002G016082F02LogK_exact : logRed q11EdgeS002G016082F02LogArgument = q11EdgeS002G016082F02LogK := by
  have hBridge1 : q11EdgeS002G016082F02LogArgument = N3.frac (147879271660926682606098040328279735309081) (6170817154591059718602667603752025000000) := rfl
  have hInt2 : (6170817154591059718602667603752025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2862300662745023227392640441760891985321 : Int) * 147879271660926682606098040328279735309081 + (-68593012347871490476146541816569807433346 : Int) * 6170817154591059718602667603752025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G016082F02LogArgument.num = (147879271660926682606098040328279735309081 : Int) ∧ q11EdgeS002G016082F02LogArgument.den = (6170817154591059718602667603752025000000 : Nat) := N3.canonical hInt2 (2862300662745023227392640441760891985321) (-68593012347871490476146541816569807433346) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 147879271660926682606098040328279735309081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (147879271660926682606098040328279735309081 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 147879271660926682606098040328279735309081 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6170817154591059718602667603752025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6170817154591059718602667603752025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6170817154591059718602667603752025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (98733074473456955497642681660032400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (147879271660926682606098040328279735309081 : Int) * 1 * (98733074473456955497642681660032400000000 : Int) = (147879271660926682606098040328279735309081 : Int) * 6170817154591059718602667603752025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G016082F02LogArgument / pow2z (4 : Int)) = N3.frac (147879271660926682606098040328279735309081) (98733074473456955497642681660032400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (98733074473456955497642681660032400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98733074473456955497642681660032399999999 rfl
  have hInt41 : (4 : Int) * 98733074473456955497642681660032400000000 < (147879271660926682606098040328279735309081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48705517088952225827723394344709605927242 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G016082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (136 : Int) - 132 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G016082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G016082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 147879271660926682606098040328279735309081 : Int) - (Nat.log2 6170817154591059718602667603752025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G016082F02LogArgument (4) he hBridge42
theorem q11EdgeS002G016082F02LogDown_exact : rdn (q11EdgeS002G016082F02LogArgument / pow2z q11EdgeS002G016082F02LogK) = q11EdgeS002G016082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G016082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G016082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G016082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082F02LogArgument = N3.frac (147879271660926682606098040328279735309081) (6170817154591059718602667603752025000000) := rfl
  have hInt10 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (197466148946913910995285363320064800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (147879271660926682606098040328279735309081 : Int) * 1 * (197466148946913910995285363320064800000000 : Int) = (147879271660926682606098040328279735309081 : Int) * 6170817154591059718602667603752025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082F02LogArgument / pow2z q11EdgeS002G016082F02LogK) = N3.frac (147879271660926682606098040328279735309081) (197466148946913910995285363320064800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (197466148946913910995285363320064800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (823406844997 : Int) * 197466148946913910995285363320064800000000 ≤ (147879271660926682606098040328279735309081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148746436424572992123119101966267184633856 rfl
  have hInt18 : (147879271660926682606098040328279735309081 : Int) * 1099511627776 < ((823406844997 : Int)+1) * 197466148946913910995285363320064800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48719712522340918872166261353797615366143 rfl
  have hBridge19 : (rdn (q11EdgeS002G016082F02LogArgument / pow2z q11EdgeS002G016082F02LogK)) = N3.frac (823406844997) 1099511627776 := root129_rdn_cert (823406844997 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G016082F02LogDown = N3.frac (823406844997) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (823406844997 : Int) * 1099511627776 = (823406844997 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G016082F02LogArgument / pow2z q11EdgeS002G016082F02LogK)) = q11EdgeS002G016082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G016082F02LogUp_exact : rup (q11EdgeS002G016082F02LogArgument / pow2z q11EdgeS002G016082F02LogK) = q11EdgeS002G016082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G016082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G016082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G016082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082F02LogArgument = N3.frac (147879271660926682606098040328279735309081) (6170817154591059718602667603752025000000) := rfl
  have hInt10 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (197466148946913910995285363320064800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (147879271660926682606098040328279735309081 : Int) * 1 * (197466148946913910995285363320064800000000 : Int) = (147879271660926682606098040328279735309081 : Int) * 6170817154591059718602667603752025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082F02LogArgument / pow2z q11EdgeS002G016082F02LogK) = N3.frac (147879271660926682606098040328279735309081) (197466148946913910995285363320064800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (197466148946913910995285363320064800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((823406844998 : Int)-1) * 197466148946913910995285363320064800000000 < (147879271660926682606098040328279735309081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148746436424572992123119101966267184633855 rfl
  have hInt18 : (147879271660926682606098040328279735309081 : Int) * 1099511627776 ≤ (823406844998 : Int) * 197466148946913910995285363320064800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48719712522340918872166261353797615366144 rfl
  have hBridge19 : (rup (q11EdgeS002G016082F02LogArgument / pow2z q11EdgeS002G016082F02LogK)) = N3.frac (823406844998) 1099511627776 := root129_rup_cert (823406844998 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G016082F02LogUp = N3.frac (411703422499) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (823406844998 : Int) * 549755813888 = (411703422499 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G016082F02LogArgument / pow2z q11EdgeS002G016082F02LogK)) = q11EdgeS002G016082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G016082F02LogY_exact : logCoordinate q11EdgeS002G016082F02LogDown = q11EdgeS002G016082F02LogY := by
  have hBridge1 : q11EdgeS002G016082F02LogDown = N3.frac (823406844997) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((823406844997 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-276104782779 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G016082F02LogDown - (1 : Rat)) = N3.frac (-276104782779) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((823406844997 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1922918472773 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G016082F02LogDown + (1 : Rat)) = N3.frac (1922918472773) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1922918472773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1922918472773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-276104782779 : Int) * 1099511627776 * (1922918472773 : Int) = (-276104782779 : Int) * 1099511627776 * (1922918472773 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G016082F02LogDown - (1 : Rat)) / (q11EdgeS002G016082F02LogDown + (1 : Rat))) = N3.frac (-276104782779) (1922918472773) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G016082F02LogDown = ((q11EdgeS002G016082F02LogDown - (1 : Rat)) / (q11EdgeS002G016082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G016082F02LogDown = N3.frac (-276104782779) (1922918472773) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G016082F02LogY = N3.frac (-276104782779) (1922918472773) := rfl
  have hInt23 : (1922918472773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1922918472773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-276104782779 : Int) * 1922918472773 = (-276104782779 : Int) * 1922918472773 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G016082F02LogDown = q11EdgeS002G016082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G016082F02LogH0 : Rat := ((38280978716039703475291693166876812942936639302441270229687801278332626443494090371145823280412540638059020352461202078582004 : Rat) / 38016436466122991485520472114802070097760285940651159371347364294548678406209947745592190026400834893516100187365505369725695)
def q11EdgeS002G016082F02LogH1 : Rat := ((10410424484335799175892036983860906734943673862810720475091118771658510312121488437595636939416219447 : Rat) / 30844015785347612624158469235975066654912472752055480152401047521894917454865916620792830597385231365)
def q11EdgeS002G016082F02LogH2 : Rat := ((564429438288839611289638716857544807802339293487495006002675935488498726304 : Rat) / 2780532136451434638776373193071400858614011975044220703259007386513550358895)
def q11EdgeS002G016082F02LogH3 : Rat := ((152848311267244838693826989800145178019609927460935 : Rat) / 1052771722907435845560886551214393392833673003541757)
def q11EdgeS002G016082F02LogH4 : Rat := ((41359874641909063140070388 : Rat) / 366063929840233027488643371)
def q11EdgeS002G016082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G016082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G016082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G016082F02LogP1 : Rat := ((76233851073438774962841 : Rat) / 3697615452931646742309529)
def q11EdgeS002G016082F02LogP2 : Rat := ((5811600049487242261672756329424802120930791281 : Rat) / 13672360037758907085206318846940173932904844201841)
def q11EdgeS002G016082F02LogP3 : Rat := ((443040652670999841185593120363257521096477893761316080445653501789321 : Rat) / 50555129753662447977752239874025470156618399546258558241072861572973642889)
def q11EdgeS002G016082F02LogP4 : Rat := ((33774695135200116704861928033660463047187984977077706746585135934488833517759003848785620961 : Rat) / 186933429002106743176717995369545858514621046982154425166066954678151014877975252247229276347789281)
def q11EdgeS002G016082F02LogP5 : Rat := ((2574775078987642787533577251423990126824553604048243976605397541159784806797628871850240982472045227973137885710201 : Rat) / 691207935747690754282190402087310365413823380739111988569952078082703243749271777192585273207287907154838185224827370358649)
def q11EdgeS002G016082F02LogP6 : Rat := ((196285019919145518711764044975995367524298766032952635604647853118741758037580934812802458989388097533025594200950742820444335748669641041 : Rat) / 2555821144409646127949192725558704068484444521468120794219896760159247735369778517463506454467399684771864426634341882086300189985866303491300266321)
theorem q11EdgeS002G016082F02LogH6_exact : hsum (q11EdgeS002G016082F02LogY ^ 2) 6 0 = q11EdgeS002G016082F02LogH6 := by
  have hBridge1 : q11EdgeS002G016082F02LogY = N3.frac (-276104782779) (1922918472773) := rfl
  have hInt2 : (1922918472773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922918472773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3697615452931646742309529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276104782779 : Int) * (-276104782779 : Int) * (3697615452931646742309529 : Int) = (76233851073438774962841 : Int) * 1922918472773 * 1922918472773 := rfl
  have hBridge6 : (q11EdgeS002G016082F02LogY * q11EdgeS002G016082F02LogY) = N3.frac (76233851073438774962841) (3697615452931646742309529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F02LogY ^ 2) = (q11EdgeS002G016082F02LogY * q11EdgeS002G016082F02LogY) := pow_two q11EdgeS002G016082F02LogY
  have hBridge8 : (q11EdgeS002G016082F02LogY ^ 2) = N3.frac (76233851073438774962841) (3697615452931646742309529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G016082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G016082F02LogH5_exact : hsum (q11EdgeS002G016082F02LogY ^ 2) 5 1 = q11EdgeS002G016082F02LogH5 := by
  have hBridge1 : q11EdgeS002G016082F02LogY = N3.frac (-276104782779) (1922918472773) := rfl
  have hInt2 : (1922918472773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922918472773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3697615452931646742309529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276104782779 : Int) * (-276104782779 : Int) * (3697615452931646742309529 : Int) = (76233851073438774962841 : Int) * 1922918472773 * 1922918472773 := rfl
  have hBridge6 : (q11EdgeS002G016082F02LogY * q11EdgeS002G016082F02LogY) = N3.frac (76233851073438774962841) (3697615452931646742309529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F02LogY ^ 2) = (q11EdgeS002G016082F02LogY * q11EdgeS002G016082F02LogY) := pow_two q11EdgeS002G016082F02LogY
  have hBridge8 : (q11EdgeS002G016082F02LogY ^ 2) = N3.frac (76233851073438774962841) (3697615452931646742309529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3697615452931646742309529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76233851073438774962841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3697615452931646742309529 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G016082F02LogY ^ 2) * q11EdgeS002G016082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G016082F02LogY ^ 2) * q11EdgeS002G016082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G016082F02LogY ^ 2) * q11EdgeS002G016082F02LogH6)) = q11EdgeS002G016082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082F02LogY ^ 2) 5 0 q11EdgeS002G016082F02LogH6 q11EdgeS002G016082F02LogH5 q11EdgeS002G016082F02LogH6_exact hBridge32
theorem q11EdgeS002G016082F02LogH4_exact : hsum (q11EdgeS002G016082F02LogY ^ 2) 4 2 = q11EdgeS002G016082F02LogH4 := by
  have hBridge1 : q11EdgeS002G016082F02LogY = N3.frac (-276104782779) (1922918472773) := rfl
  have hInt2 : (1922918472773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922918472773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3697615452931646742309529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276104782779 : Int) * (-276104782779 : Int) * (3697615452931646742309529 : Int) = (76233851073438774962841 : Int) * 1922918472773 * 1922918472773 := rfl
  have hBridge6 : (q11EdgeS002G016082F02LogY * q11EdgeS002G016082F02LogY) = N3.frac (76233851073438774962841) (3697615452931646742309529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F02LogY ^ 2) = (q11EdgeS002G016082F02LogY * q11EdgeS002G016082F02LogY) := pow_two q11EdgeS002G016082F02LogY
  have hBridge8 : (q11EdgeS002G016082F02LogY ^ 2) = N3.frac (76233851073438774962841) (3697615452931646742309529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082F02LogH4 = N3.frac (41359874641909063140070388) (366063929840233027488643371) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3697615452931646742309529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40673769982248114165404819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76233851073438774962841 : Int) * (1 : Int) * (40673769982248114165404819 : Int) = (76233851073438774962841 : Int) * 3697615452931646742309529 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G016082F02LogY ^ 2) * q11EdgeS002G016082F02LogH5) = N3.frac (76233851073438774962841) (40673769982248114165404819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40673769982248114165404819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (366063929840233027488643371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40673769982248114165404819 + (76233851073438774962841 : Int) * 9) * (366063929840233027488643371 : Int) = (41359874641909063140070388 : Int) * 9 * 40673769982248114165404819 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G016082F02LogY ^ 2) * q11EdgeS002G016082F02LogH5)) = N3.frac (41359874641909063140070388) (366063929840233027488643371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (366063929840233027488643371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (366063929840233027488643371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41359874641909063140070388 : Int) * 366063929840233027488643371 = (41359874641909063140070388 : Int) * 366063929840233027488643371 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G016082F02LogY ^ 2) * q11EdgeS002G016082F02LogH5)) = q11EdgeS002G016082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082F02LogY ^ 2) 4 1 q11EdgeS002G016082F02LogH5 q11EdgeS002G016082F02LogH4 q11EdgeS002G016082F02LogH5_exact hBridge32
theorem q11EdgeS002G016082F02LogH3_exact : hsum (q11EdgeS002G016082F02LogY ^ 2) 3 3 = q11EdgeS002G016082F02LogH3 := by
  have hBridge1 : q11EdgeS002G016082F02LogY = N3.frac (-276104782779) (1922918472773) := rfl
  have hInt2 : (1922918472773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922918472773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3697615452931646742309529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276104782779 : Int) * (-276104782779 : Int) * (3697615452931646742309529 : Int) = (76233851073438774962841 : Int) * 1922918472773 * 1922918472773 := rfl
  have hBridge6 : (q11EdgeS002G016082F02LogY * q11EdgeS002G016082F02LogY) = N3.frac (76233851073438774962841) (3697615452931646742309529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F02LogY ^ 2) = (q11EdgeS002G016082F02LogY * q11EdgeS002G016082F02LogY) := pow_two q11EdgeS002G016082F02LogY
  have hBridge8 : (q11EdgeS002G016082F02LogY ^ 2) = N3.frac (76233851073438774962841) (3697615452931646742309529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082F02LogH3 = N3.frac (152848311267244838693826989800145178019609927460935) (1052771722907435845560886551214393392833673003541757) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082F02LogH4 = N3.frac (41359874641909063140070388) (366063929840233027488643371) := rfl
  have hInt19 : (3697615452931646742309529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (366063929840233027488643371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (150395960415347977937269507316341913261953286220251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76233851073438774962841 : Int) * (41359874641909063140070388 : Int) * (150395960415347977937269507316341913261953286220251 : Int) = (350335835985265822365354640543323536808091605812 : Int) * 3697615452931646742309529 * 366063929840233027488643371 := rfl
  have hBridge23 : ((q11EdgeS002G016082F02LogY ^ 2) * q11EdgeS002G016082F02LogH4) = N3.frac (350335835985265822365354640543323536808091605812) (150395960415347977937269507316341913261953286220251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (150395960415347977937269507316341913261953286220251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1052771722907435845560886551214393392833673003541757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 150395960415347977937269507316341913261953286220251 + (350335835985265822365354640543323536808091605812 : Int) * 7) * (1052771722907435845560886551214393392833673003541757 : Int) = (152848311267244838693826989800145178019609927460935 : Int) * 7 * 150395960415347977937269507316341913261953286220251 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G016082F02LogY ^ 2) * q11EdgeS002G016082F02LogH4)) = N3.frac (152848311267244838693826989800145178019609927460935) (1052771722907435845560886551214393392833673003541757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1052771722907435845560886551214393392833673003541757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1052771722907435845560886551214393392833673003541757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (152848311267244838693826989800145178019609927460935 : Int) * 1052771722907435845560886551214393392833673003541757 = (152848311267244838693826989800145178019609927460935 : Int) * 1052771722907435845560886551214393392833673003541757 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G016082F02LogY ^ 2) * q11EdgeS002G016082F02LogH4)) = q11EdgeS002G016082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082F02LogY ^ 2) 3 2 q11EdgeS002G016082F02LogH4 q11EdgeS002G016082F02LogH3 q11EdgeS002G016082F02LogH4_exact hBridge32
theorem q11EdgeS002G016082F02LogH2_exact : hsum (q11EdgeS002G016082F02LogY ^ 2) 2 4 = q11EdgeS002G016082F02LogH2 := by
  have hBridge1 : q11EdgeS002G016082F02LogY = N3.frac (-276104782779) (1922918472773) := rfl
  have hInt2 : (1922918472773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922918472773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3697615452931646742309529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276104782779 : Int) * (-276104782779 : Int) * (3697615452931646742309529 : Int) = (76233851073438774962841 : Int) * 1922918472773 * 1922918472773 := rfl
  have hBridge6 : (q11EdgeS002G016082F02LogY * q11EdgeS002G016082F02LogY) = N3.frac (76233851073438774962841) (3697615452931646742309529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F02LogY ^ 2) = (q11EdgeS002G016082F02LogY * q11EdgeS002G016082F02LogY) := pow_two q11EdgeS002G016082F02LogY
  have hBridge8 : (q11EdgeS002G016082F02LogY ^ 2) = N3.frac (76233851073438774962841) (3697615452931646742309529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082F02LogH2 = N3.frac (564429438288839611289638716857544807802339293487495006002675935488498726304) (2780532136451434638776373193071400858614011975044220703259007386513550358895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082F02LogH3 = N3.frac (152848311267244838693826989800145178019609927460935) (1052771722907435845560886551214393392833673003541757) := rfl
  have hInt19 : (3697615452931646742309529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1052771722907435845560886551214393392833673003541757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (556106427290286927755274638614280171722802395008844140651801477302710071779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76233851073438774962841 : Int) * (152848311267244838693826989800145178019609927460935 : Int) * (556106427290286927755274638614280171722802395008844140651801477302710071779 : Int) = (1664602199710536706872815648652927215907379695730173070174891637157730905 : Int) * 3697615452931646742309529 * 1052771722907435845560886551214393392833673003541757 := rfl
  have hBridge23 : ((q11EdgeS002G016082F02LogY ^ 2) * q11EdgeS002G016082F02LogH3) = N3.frac (1664602199710536706872815648652927215907379695730173070174891637157730905) (556106427290286927755274638614280171722802395008844140651801477302710071779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (556106427290286927755274638614280171722802395008844140651801477302710071779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2780532136451434638776373193071400858614011975044220703259007386513550358895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 556106427290286927755274638614280171722802395008844140651801477302710071779 + (1664602199710536706872815648652927215907379695730173070174891637157730905 : Int) * 5) * (2780532136451434638776373193071400858614011975044220703259007386513550358895 : Int) = (564429438288839611289638716857544807802339293487495006002675935488498726304 : Int) * 5 * 556106427290286927755274638614280171722802395008844140651801477302710071779 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G016082F02LogY ^ 2) * q11EdgeS002G016082F02LogH3)) = N3.frac (564429438288839611289638716857544807802339293487495006002675935488498726304) (2780532136451434638776373193071400858614011975044220703259007386513550358895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2780532136451434638776373193071400858614011975044220703259007386513550358895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2780532136451434638776373193071400858614011975044220703259007386513550358895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (564429438288839611289638716857544807802339293487495006002675935488498726304 : Int) * 2780532136451434638776373193071400858614011975044220703259007386513550358895 = (564429438288839611289638716857544807802339293487495006002675935488498726304 : Int) * 2780532136451434638776373193071400858614011975044220703259007386513550358895 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G016082F02LogY ^ 2) * q11EdgeS002G016082F02LogH3)) = q11EdgeS002G016082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082F02LogY ^ 2) 2 3 q11EdgeS002G016082F02LogH3 q11EdgeS002G016082F02LogH2 q11EdgeS002G016082F02LogH3_exact hBridge32
theorem q11EdgeS002G016082F02LogH1_exact : hsum (q11EdgeS002G016082F02LogY ^ 2) 1 5 = q11EdgeS002G016082F02LogH1 := by
  have hBridge1 : q11EdgeS002G016082F02LogY = N3.frac (-276104782779) (1922918472773) := rfl
  have hInt2 : (1922918472773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922918472773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3697615452931646742309529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276104782779 : Int) * (-276104782779 : Int) * (3697615452931646742309529 : Int) = (76233851073438774962841 : Int) * 1922918472773 * 1922918472773 := rfl
  have hBridge6 : (q11EdgeS002G016082F02LogY * q11EdgeS002G016082F02LogY) = N3.frac (76233851073438774962841) (3697615452931646742309529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F02LogY ^ 2) = (q11EdgeS002G016082F02LogY * q11EdgeS002G016082F02LogY) := pow_two q11EdgeS002G016082F02LogY
  have hBridge8 : (q11EdgeS002G016082F02LogY ^ 2) = N3.frac (76233851073438774962841) (3697615452931646742309529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082F02LogH1 = N3.frac (10410424484335799175892036983860906734943673862810720475091118771658510312121488437595636939416219447) (30844015785347612624158469235975066654912472752055480152401047521894917454865916620792830597385231365) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082F02LogH2 = N3.frac (564429438288839611289638716857544807802339293487495006002675935488498726304) (2780532136451434638776373193071400858614011975044220703259007386513550358895) := rfl
  have hInt19 : (3697615452931646742309529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2780532136451434638776373193071400858614011975044220703259007386513550358895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10281338595115870874719489745325022218304157584018493384133682507298305818288638873597610199128410455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76233851073438774962841 : Int) * (564429438288839611289638716857544807802339293487495006002675935488498726304 : Int) * (10281338595115870874719489745325022218304157584018493384133682507298305818288638873597610199128410455 : Int) = (43028629739976100390849079511961505546505426264075696985812088120068164610949854666008913429269664 : Int) * 3697615452931646742309529 * 2780532136451434638776373193071400858614011975044220703259007386513550358895 := rfl
  have hBridge23 : ((q11EdgeS002G016082F02LogY ^ 2) * q11EdgeS002G016082F02LogH2) = N3.frac (43028629739976100390849079511961505546505426264075696985812088120068164610949854666008913429269664) (10281338595115870874719489745325022218304157584018493384133682507298305818288638873597610199128410455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10281338595115870874719489745325022218304157584018493384133682507298305818288638873597610199128410455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (30844015785347612624158469235975066654912472752055480152401047521894917454865916620792830597385231365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10281338595115870874719489745325022218304157584018493384133682507298305818288638873597610199128410455 + (43028629739976100390849079511961505546505426264075696985812088120068164610949854666008913429269664 : Int) * 3) * (30844015785347612624158469235975066654912472752055480152401047521894917454865916620792830597385231365 : Int) = (10410424484335799175892036983860906734943673862810720475091118771658510312121488437595636939416219447 : Int) * 3 * 10281338595115870874719489745325022218304157584018493384133682507298305818288638873597610199128410455 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G016082F02LogY ^ 2) * q11EdgeS002G016082F02LogH2)) = N3.frac (10410424484335799175892036983860906734943673862810720475091118771658510312121488437595636939416219447) (30844015785347612624158469235975066654912472752055480152401047521894917454865916620792830597385231365) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30844015785347612624158469235975066654912472752055480152401047521894917454865916620792830597385231365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30844015785347612624158469235975066654912472752055480152401047521894917454865916620792830597385231365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10410424484335799175892036983860906734943673862810720475091118771658510312121488437595636939416219447 : Int) * 30844015785347612624158469235975066654912472752055480152401047521894917454865916620792830597385231365 = (10410424484335799175892036983860906734943673862810720475091118771658510312121488437595636939416219447 : Int) * 30844015785347612624158469235975066654912472752055480152401047521894917454865916620792830597385231365 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G016082F02LogY ^ 2) * q11EdgeS002G016082F02LogH2)) = q11EdgeS002G016082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082F02LogY ^ 2) 1 4 q11EdgeS002G016082F02LogH2 q11EdgeS002G016082F02LogH1 q11EdgeS002G016082F02LogH2_exact hBridge32
theorem q11EdgeS002G016082F02LogH0_exact : hsum (q11EdgeS002G016082F02LogY ^ 2) 0 6 = q11EdgeS002G016082F02LogH0 := by
  have hBridge1 : q11EdgeS002G016082F02LogY = N3.frac (-276104782779) (1922918472773) := rfl
  have hInt2 : (1922918472773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1922918472773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3697615452931646742309529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-276104782779 : Int) * (-276104782779 : Int) * (3697615452931646742309529 : Int) = (76233851073438774962841 : Int) * 1922918472773 * 1922918472773 := rfl
  have hBridge6 : (q11EdgeS002G016082F02LogY * q11EdgeS002G016082F02LogY) = N3.frac (76233851073438774962841) (3697615452931646742309529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F02LogY ^ 2) = (q11EdgeS002G016082F02LogY * q11EdgeS002G016082F02LogY) := pow_two q11EdgeS002G016082F02LogY
  have hBridge8 : (q11EdgeS002G016082F02LogY ^ 2) = N3.frac (76233851073438774962841) (3697615452931646742309529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082F02LogH0 = N3.frac (38280978716039703475291693166876812942936639302441270229687801278332626443494090371145823280412540638059020352461202078582004) (38016436466122991485520472114802070097760285940651159371347364294548678406209947745592190026400834893516100187365505369725695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082F02LogH1 = N3.frac (10410424484335799175892036983860906734943673862810720475091118771658510312121488437595636939416219447) (30844015785347612624158469235975066654912472752055480152401047521894917454865916620792830597385231365) := rfl
  have hInt19 : (3697615452931646742309529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30844015785347612624158469235975066654912472752055480152401047521894917454865916620792830597385231365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38016436466122991485520472114802070097760285940651159371347364294548678406209947745592190026400834893516100187365505369725695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76233851073438774962841 : Int) * (10410424484335799175892036983860906734943673862810720475091118771658510312121488437595636939416219447 : Int) * (38016436466122991485520472114802070097760285940651159371347364294548678406209947745592190026400834893516100187365505369725695 : Int) = (264542249916711989771221052074742845176353361790110858340436983783948037284142625553633254011705744542920165095696708856309 : Int) * 3697615452931646742309529 * 30844015785347612624158469235975066654912472752055480152401047521894917454865916620792830597385231365 := rfl
  have hBridge23 : ((q11EdgeS002G016082F02LogY ^ 2) * q11EdgeS002G016082F02LogH1) = N3.frac (264542249916711989771221052074742845176353361790110858340436983783948037284142625553633254011705744542920165095696708856309) (38016436466122991485520472114802070097760285940651159371347364294548678406209947745592190026400834893516100187365505369725695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38016436466122991485520472114802070097760285940651159371347364294548678406209947745592190026400834893516100187365505369725695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (38016436466122991485520472114802070097760285940651159371347364294548678406209947745592190026400834893516100187365505369725695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38016436466122991485520472114802070097760285940651159371347364294548678406209947745592190026400834893516100187365505369725695 + (264542249916711989771221052074742845176353361790110858340436983783948037284142625553633254011705744542920165095696708856309 : Int) * 1) * (38016436466122991485520472114802070097760285940651159371347364294548678406209947745592190026400834893516100187365505369725695 : Int) = (38280978716039703475291693166876812942936639302441270229687801278332626443494090371145823280412540638059020352461202078582004 : Int) * 1 * 38016436466122991485520472114802070097760285940651159371347364294548678406209947745592190026400834893516100187365505369725695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G016082F02LogY ^ 2) * q11EdgeS002G016082F02LogH1)) = N3.frac (38280978716039703475291693166876812942936639302441270229687801278332626443494090371145823280412540638059020352461202078582004) (38016436466122991485520472114802070097760285940651159371347364294548678406209947745592190026400834893516100187365505369725695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38016436466122991485520472114802070097760285940651159371347364294548678406209947745592190026400834893516100187365505369725695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38016436466122991485520472114802070097760285940651159371347364294548678406209947745592190026400834893516100187365505369725695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38280978716039703475291693166876812942936639302441270229687801278332626443494090371145823280412540638059020352461202078582004 : Int) * 38016436466122991485520472114802070097760285940651159371347364294548678406209947745592190026400834893516100187365505369725695 = (38280978716039703475291693166876812942936639302441270229687801278332626443494090371145823280412540638059020352461202078582004 : Int) * 38016436466122991485520472114802070097760285940651159371347364294548678406209947745592190026400834893516100187365505369725695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G016082F02LogY ^ 2) * q11EdgeS002G016082F02LogH1)) = q11EdgeS002G016082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082F02LogY ^ 2) 0 5 q11EdgeS002G016082F02LogH1 q11EdgeS002G016082F02LogH0 q11EdgeS002G016082F02LogH1_exact hBridge32
theorem q11EdgeS002G016082F02LogP0_exact : (q11EdgeS002G016082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G016082F02LogP0 := by
  have hBridge1 : q11EdgeS002G016082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G016082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G016082F02LogP1_exact : (q11EdgeS002G016082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G016082F02LogP1 := by
  have hBridge1 : q11EdgeS002G016082F02LogP1 = N3.frac (76233851073438774962841) (3697615452931646742309529) := rfl
  have hBridge2 : q11EdgeS002G016082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G016082F02LogY = N3.frac (-276104782779) (1922918472773) := rfl
  have hInt4 : (1922918472773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922918472773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3697615452931646742309529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-276104782779 : Int) * (-276104782779 : Int) * (3697615452931646742309529 : Int) = (76233851073438774962841 : Int) * 1922918472773 * 1922918472773 := rfl
  have hBridge8 : (q11EdgeS002G016082F02LogY * q11EdgeS002G016082F02LogY) = N3.frac (76233851073438774962841) (3697615452931646742309529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082F02LogY ^ 2) = (q11EdgeS002G016082F02LogY * q11EdgeS002G016082F02LogY) := pow_two q11EdgeS002G016082F02LogY
  have hBridge10 : (q11EdgeS002G016082F02LogY ^ 2) = N3.frac (76233851073438774962841) (3697615452931646742309529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3697615452931646742309529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3697615452931646742309529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (76233851073438774962841 : Int) * (3697615452931646742309529 : Int) = (76233851073438774962841 : Int) * 1 * 3697615452931646742309529 := rfl
  have hBridge15 : (q11EdgeS002G016082F02LogP0 * (q11EdgeS002G016082F02LogY ^ 2)) = N3.frac (76233851073438774962841) (3697615452931646742309529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3697615452931646742309529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3697615452931646742309529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (76233851073438774962841 : Int) * 3697615452931646742309529 = (76233851073438774962841 : Int) * 3697615452931646742309529 := rfl
  have hBridge19 : (q11EdgeS002G016082F02LogP0 * (q11EdgeS002G016082F02LogY ^ 2)) = q11EdgeS002G016082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082F02LogY ^ 2) 0 q11EdgeS002G016082F02LogP0 q11EdgeS002G016082F02LogP1 q11EdgeS002G016082F02LogP0_exact hBridge19
theorem q11EdgeS002G016082F02LogP2_exact : (q11EdgeS002G016082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G016082F02LogP2 := by
  have hBridge1 : q11EdgeS002G016082F02LogP2 = N3.frac (5811600049487242261672756329424802120930791281) (13672360037758907085206318846940173932904844201841) := rfl
  have hBridge2 : q11EdgeS002G016082F02LogP1 = N3.frac (76233851073438774962841) (3697615452931646742309529) := rfl
  have hBridge3 : q11EdgeS002G016082F02LogY = N3.frac (-276104782779) (1922918472773) := rfl
  have hInt4 : (1922918472773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922918472773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3697615452931646742309529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-276104782779 : Int) * (-276104782779 : Int) * (3697615452931646742309529 : Int) = (76233851073438774962841 : Int) * 1922918472773 * 1922918472773 := rfl
  have hBridge8 : (q11EdgeS002G016082F02LogY * q11EdgeS002G016082F02LogY) = N3.frac (76233851073438774962841) (3697615452931646742309529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082F02LogY ^ 2) = (q11EdgeS002G016082F02LogY * q11EdgeS002G016082F02LogY) := pow_two q11EdgeS002G016082F02LogY
  have hBridge10 : (q11EdgeS002G016082F02LogY ^ 2) = N3.frac (76233851073438774962841) (3697615452931646742309529) := hBridge9.trans hBridge8
  have hInt11 : (3697615452931646742309529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3697615452931646742309529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13672360037758907085206318846940173932904844201841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (76233851073438774962841 : Int) * (76233851073438774962841 : Int) * (13672360037758907085206318846940173932904844201841 : Int) = (5811600049487242261672756329424802120930791281 : Int) * 3697615452931646742309529 * 3697615452931646742309529 := rfl
  have hBridge15 : (q11EdgeS002G016082F02LogP1 * (q11EdgeS002G016082F02LogY ^ 2)) = N3.frac (5811600049487242261672756329424802120930791281) (13672360037758907085206318846940173932904844201841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13672360037758907085206318846940173932904844201841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13672360037758907085206318846940173932904844201841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5811600049487242261672756329424802120930791281 : Int) * 13672360037758907085206318846940173932904844201841 = (5811600049487242261672756329424802120930791281 : Int) * 13672360037758907085206318846940173932904844201841 := rfl
  have hBridge19 : (q11EdgeS002G016082F02LogP1 * (q11EdgeS002G016082F02LogY ^ 2)) = q11EdgeS002G016082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082F02LogY ^ 2) 1 q11EdgeS002G016082F02LogP1 q11EdgeS002G016082F02LogP2 q11EdgeS002G016082F02LogP1_exact hBridge19
theorem q11EdgeS002G016082F02LogP3_exact : (q11EdgeS002G016082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G016082F02LogP3 := by
  have hBridge1 : q11EdgeS002G016082F02LogP3 = N3.frac (443040652670999841185593120363257521096477893761316080445653501789321) (50555129753662447977752239874025470156618399546258558241072861572973642889) := rfl
  have hBridge2 : q11EdgeS002G016082F02LogP2 = N3.frac (5811600049487242261672756329424802120930791281) (13672360037758907085206318846940173932904844201841) := rfl
  have hBridge3 : q11EdgeS002G016082F02LogY = N3.frac (-276104782779) (1922918472773) := rfl
  have hInt4 : (1922918472773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922918472773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3697615452931646742309529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-276104782779 : Int) * (-276104782779 : Int) * (3697615452931646742309529 : Int) = (76233851073438774962841 : Int) * 1922918472773 * 1922918472773 := rfl
  have hBridge8 : (q11EdgeS002G016082F02LogY * q11EdgeS002G016082F02LogY) = N3.frac (76233851073438774962841) (3697615452931646742309529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082F02LogY ^ 2) = (q11EdgeS002G016082F02LogY * q11EdgeS002G016082F02LogY) := pow_two q11EdgeS002G016082F02LogY
  have hBridge10 : (q11EdgeS002G016082F02LogY ^ 2) = N3.frac (76233851073438774962841) (3697615452931646742309529) := hBridge9.trans hBridge8
  have hInt11 : (13672360037758907085206318846940173932904844201841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3697615452931646742309529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50555129753662447977752239874025470156618399546258558241072861572973642889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5811600049487242261672756329424802120930791281 : Int) * (76233851073438774962841 : Int) * (50555129753662447977752239874025470156618399546258558241072861572973642889 : Int) = (443040652670999841185593120363257521096477893761316080445653501789321 : Int) * 13672360037758907085206318846940173932904844201841 * 3697615452931646742309529 := rfl
  have hBridge15 : (q11EdgeS002G016082F02LogP2 * (q11EdgeS002G016082F02LogY ^ 2)) = N3.frac (443040652670999841185593120363257521096477893761316080445653501789321) (50555129753662447977752239874025470156618399546258558241072861572973642889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50555129753662447977752239874025470156618399546258558241072861572973642889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50555129753662447977752239874025470156618399546258558241072861572973642889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (443040652670999841185593120363257521096477893761316080445653501789321 : Int) * 50555129753662447977752239874025470156618399546258558241072861572973642889 = (443040652670999841185593120363257521096477893761316080445653501789321 : Int) * 50555129753662447977752239874025470156618399546258558241072861572973642889 := rfl
  have hBridge19 : (q11EdgeS002G016082F02LogP2 * (q11EdgeS002G016082F02LogY ^ 2)) = q11EdgeS002G016082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082F02LogY ^ 2) 2 q11EdgeS002G016082F02LogP2 q11EdgeS002G016082F02LogP3 q11EdgeS002G016082F02LogP2_exact hBridge19
theorem q11EdgeS002G016082F02LogP4_exact : (q11EdgeS002G016082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G016082F02LogP4 := by
  have hBridge1 : q11EdgeS002G016082F02LogP4 = N3.frac (33774695135200116704861928033660463047187984977077706746585135934488833517759003848785620961) (186933429002106743176717995369545858514621046982154425166066954678151014877975252247229276347789281) := rfl
  have hBridge2 : q11EdgeS002G016082F02LogP3 = N3.frac (443040652670999841185593120363257521096477893761316080445653501789321) (50555129753662447977752239874025470156618399546258558241072861572973642889) := rfl
  have hBridge3 : q11EdgeS002G016082F02LogY = N3.frac (-276104782779) (1922918472773) := rfl
  have hInt4 : (1922918472773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922918472773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3697615452931646742309529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-276104782779 : Int) * (-276104782779 : Int) * (3697615452931646742309529 : Int) = (76233851073438774962841 : Int) * 1922918472773 * 1922918472773 := rfl
  have hBridge8 : (q11EdgeS002G016082F02LogY * q11EdgeS002G016082F02LogY) = N3.frac (76233851073438774962841) (3697615452931646742309529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082F02LogY ^ 2) = (q11EdgeS002G016082F02LogY * q11EdgeS002G016082F02LogY) := pow_two q11EdgeS002G016082F02LogY
  have hBridge10 : (q11EdgeS002G016082F02LogY ^ 2) = N3.frac (76233851073438774962841) (3697615452931646742309529) := hBridge9.trans hBridge8
  have hInt11 : (50555129753662447977752239874025470156618399546258558241072861572973642889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3697615452931646742309529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (186933429002106743176717995369545858514621046982154425166066954678151014877975252247229276347789281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (443040652670999841185593120363257521096477893761316080445653501789321 : Int) * (76233851073438774962841 : Int) * (186933429002106743176717995369545858514621046982154425166066954678151014877975252247229276347789281 : Int) = (33774695135200116704861928033660463047187984977077706746585135934488833517759003848785620961 : Int) * 50555129753662447977752239874025470156618399546258558241072861572973642889 * 3697615452931646742309529 := rfl
  have hBridge15 : (q11EdgeS002G016082F02LogP3 * (q11EdgeS002G016082F02LogY ^ 2)) = N3.frac (33774695135200116704861928033660463047187984977077706746585135934488833517759003848785620961) (186933429002106743176717995369545858514621046982154425166066954678151014877975252247229276347789281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (186933429002106743176717995369545858514621046982154425166066954678151014877975252247229276347789281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (186933429002106743176717995369545858514621046982154425166066954678151014877975252247229276347789281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33774695135200116704861928033660463047187984977077706746585135934488833517759003848785620961 : Int) * 186933429002106743176717995369545858514621046982154425166066954678151014877975252247229276347789281 = (33774695135200116704861928033660463047187984977077706746585135934488833517759003848785620961 : Int) * 186933429002106743176717995369545858514621046982154425166066954678151014877975252247229276347789281 := rfl
  have hBridge19 : (q11EdgeS002G016082F02LogP3 * (q11EdgeS002G016082F02LogY ^ 2)) = q11EdgeS002G016082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082F02LogY ^ 2) 3 q11EdgeS002G016082F02LogP3 q11EdgeS002G016082F02LogP4 q11EdgeS002G016082F02LogP3_exact hBridge19
theorem q11EdgeS002G016082F02LogP5_exact : (q11EdgeS002G016082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G016082F02LogP5 := by
  have hBridge1 : q11EdgeS002G016082F02LogP5 = N3.frac (2574775078987642787533577251423990126824553604048243976605397541159784806797628871850240982472045227973137885710201) (691207935747690754282190402087310365413823380739111988569952078082703243749271777192585273207287907154838185224827370358649) := rfl
  have hBridge2 : q11EdgeS002G016082F02LogP4 = N3.frac (33774695135200116704861928033660463047187984977077706746585135934488833517759003848785620961) (186933429002106743176717995369545858514621046982154425166066954678151014877975252247229276347789281) := rfl
  have hBridge3 : q11EdgeS002G016082F02LogY = N3.frac (-276104782779) (1922918472773) := rfl
  have hInt4 : (1922918472773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922918472773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3697615452931646742309529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-276104782779 : Int) * (-276104782779 : Int) * (3697615452931646742309529 : Int) = (76233851073438774962841 : Int) * 1922918472773 * 1922918472773 := rfl
  have hBridge8 : (q11EdgeS002G016082F02LogY * q11EdgeS002G016082F02LogY) = N3.frac (76233851073438774962841) (3697615452931646742309529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082F02LogY ^ 2) = (q11EdgeS002G016082F02LogY * q11EdgeS002G016082F02LogY) := pow_two q11EdgeS002G016082F02LogY
  have hBridge10 : (q11EdgeS002G016082F02LogY ^ 2) = N3.frac (76233851073438774962841) (3697615452931646742309529) := hBridge9.trans hBridge8
  have hInt11 : (186933429002106743176717995369545858514621046982154425166066954678151014877975252247229276347789281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3697615452931646742309529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (691207935747690754282190402087310365413823380739111988569952078082703243749271777192585273207287907154838185224827370358649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33774695135200116704861928033660463047187984977077706746585135934488833517759003848785620961 : Int) * (76233851073438774962841 : Int) * (691207935747690754282190402087310365413823380739111988569952078082703243749271777192585273207287907154838185224827370358649 : Int) = (2574775078987642787533577251423990126824553604048243976605397541159784806797628871850240982472045227973137885710201 : Int) * 186933429002106743176717995369545858514621046982154425166066954678151014877975252247229276347789281 * 3697615452931646742309529 := rfl
  have hBridge15 : (q11EdgeS002G016082F02LogP4 * (q11EdgeS002G016082F02LogY ^ 2)) = N3.frac (2574775078987642787533577251423990126824553604048243976605397541159784806797628871850240982472045227973137885710201) (691207935747690754282190402087310365413823380739111988569952078082703243749271777192585273207287907154838185224827370358649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (691207935747690754282190402087310365413823380739111988569952078082703243749271777192585273207287907154838185224827370358649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (691207935747690754282190402087310365413823380739111988569952078082703243749271777192585273207287907154838185224827370358649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2574775078987642787533577251423990126824553604048243976605397541159784806797628871850240982472045227973137885710201 : Int) * 691207935747690754282190402087310365413823380739111988569952078082703243749271777192585273207287907154838185224827370358649 = (2574775078987642787533577251423990126824553604048243976605397541159784806797628871850240982472045227973137885710201 : Int) * 691207935747690754282190402087310365413823380739111988569952078082703243749271777192585273207287907154838185224827370358649 := rfl
  have hBridge19 : (q11EdgeS002G016082F02LogP4 * (q11EdgeS002G016082F02LogY ^ 2)) = q11EdgeS002G016082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082F02LogY ^ 2) 4 q11EdgeS002G016082F02LogP4 q11EdgeS002G016082F02LogP5 q11EdgeS002G016082F02LogP4_exact hBridge19
theorem q11EdgeS002G016082F02LogP6_exact : (q11EdgeS002G016082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G016082F02LogP6 := by
  have hBridge1 : q11EdgeS002G016082F02LogP6 = N3.frac (196285019919145518711764044975995367524298766032952635604647853118741758037580934812802458989388097533025594200950742820444335748669641041) (2555821144409646127949192725558704068484444521468120794219896760159247735369778517463506454467399684771864426634341882086300189985866303491300266321) := rfl
  have hBridge2 : q11EdgeS002G016082F02LogP5 = N3.frac (2574775078987642787533577251423990126824553604048243976605397541159784806797628871850240982472045227973137885710201) (691207935747690754282190402087310365413823380739111988569952078082703243749271777192585273207287907154838185224827370358649) := rfl
  have hBridge3 : q11EdgeS002G016082F02LogY = N3.frac (-276104782779) (1922918472773) := rfl
  have hInt4 : (1922918472773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1922918472773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3697615452931646742309529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-276104782779 : Int) * (-276104782779 : Int) * (3697615452931646742309529 : Int) = (76233851073438774962841 : Int) * 1922918472773 * 1922918472773 := rfl
  have hBridge8 : (q11EdgeS002G016082F02LogY * q11EdgeS002G016082F02LogY) = N3.frac (76233851073438774962841) (3697615452931646742309529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082F02LogY ^ 2) = (q11EdgeS002G016082F02LogY * q11EdgeS002G016082F02LogY) := pow_two q11EdgeS002G016082F02LogY
  have hBridge10 : (q11EdgeS002G016082F02LogY ^ 2) = N3.frac (76233851073438774962841) (3697615452931646742309529) := hBridge9.trans hBridge8
  have hInt11 : (691207935747690754282190402087310365413823380739111988569952078082703243749271777192585273207287907154838185224827370358649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3697615452931646742309529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2555821144409646127949192725558704068484444521468120794219896760159247735369778517463506454467399684771864426634341882086300189985866303491300266321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2574775078987642787533577251423990126824553604048243976605397541159784806797628871850240982472045227973137885710201 : Int) * (76233851073438774962841 : Int) * (2555821144409646127949192725558704068484444521468120794219896760159247735369778517463506454467399684771864426634341882086300189985866303491300266321 : Int) = (196285019919145518711764044975995367524298766032952635604647853118741758037580934812802458989388097533025594200950742820444335748669641041 : Int) * 691207935747690754282190402087310365413823380739111988569952078082703243749271777192585273207287907154838185224827370358649 * 3697615452931646742309529 := rfl
  have hBridge15 : (q11EdgeS002G016082F02LogP5 * (q11EdgeS002G016082F02LogY ^ 2)) = N3.frac (196285019919145518711764044975995367524298766032952635604647853118741758037580934812802458989388097533025594200950742820444335748669641041) (2555821144409646127949192725558704068484444521468120794219896760159247735369778517463506454467399684771864426634341882086300189985866303491300266321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2555821144409646127949192725558704068484444521468120794219896760159247735369778517463506454467399684771864426634341882086300189985866303491300266321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2555821144409646127949192725558704068484444521468120794219896760159247735369778517463506454467399684771864426634341882086300189985866303491300266321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (196285019919145518711764044975995367524298766032952635604647853118741758037580934812802458989388097533025594200950742820444335748669641041 : Int) * 2555821144409646127949192725558704068484444521468120794219896760159247735369778517463506454467399684771864426634341882086300189985866303491300266321 = (196285019919145518711764044975995367524298766032952635604647853118741758037580934812802458989388097533025594200950742820444335748669641041 : Int) * 2555821144409646127949192725558704068484444521468120794219896760159247735369778517463506454467399684771864426634341882086300189985866303491300266321 := rfl
  have hBridge19 : (q11EdgeS002G016082F02LogP5 * (q11EdgeS002G016082F02LogY ^ 2)) = q11EdgeS002G016082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082F02LogY ^ 2) 5 q11EdgeS002G016082F02LogP5 q11EdgeS002G016082F02LogP6 q11EdgeS002G016082F02LogP5_exact hBridge19
def q11EdgeS002G016082F02LogPositive : QI := ⟨((873167521901 : Rat) / 274877906944), ((436583760957 : Rat) / 137438953472)⟩
theorem q11EdgeS002G016082F02LogPositive_exact : logPos q11EdgeS002G016082F02LogArgument q11EdgeS002G016082F02LogK = q11EdgeS002G016082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G016082F02LogArgument q11EdgeS002G016082F02LogK q11EdgeS002G016082F02LogDown q11EdgeS002G016082F02LogUp q11EdgeS002G016082F02LogY q11EdgeS002G016082F02LogH0 q11EdgeS002G016082F02LogP6 q11EdgeS002G016082F02LogPositive
    q11EdgeS002G016082F02LogDown_exact q11EdgeS002G016082F02LogUp_exact q11EdgeS002G016082F02LogY_exact q11EdgeS002G016082F02LogH0_exact q11EdgeS002G016082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082F02LogDown = N3.frac (823406844997) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G016082F02LogUp = N3.frac (411703422499) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G016082F02LogY = N3.frac (-276104782779) (1922918472773) := rfl
  have hBridge7 : q11EdgeS002G016082F02LogH0 = N3.frac (38280978716039703475291693166876812942936639302441270229687801278332626443494090371145823280412540638059020352461202078582004) (38016436466122991485520472114802070097760285940651159371347364294548678406209947745592190026400834893516100187365505369725695) := rfl
  have hBridge8 : q11EdgeS002G016082F02LogP6 = N3.frac (196285019919145518711764044975995367524298766032952635604647853118741758037580934812802458989388097533025594200950742820444335748669641041) (2555821144409646127949192725558704068484444521468120794219896760159247735369778517463506454467399684771864426634341882086300189985866303491300266321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (823406844997 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 823406844996 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G016082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1922918472773 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1922918472772 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-276104782779 : Int) * 1 < (0 : Int) * 1922918472773 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276104782778 rfl
  have hBridge16 : q11EdgeS002G016082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G016082F02LogY) = N3.frac (276104782779) (1922918472773) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-276104782779) (1922918472773))
  have hInt18 : (1922918472773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (38016436466122991485520472114802070097760285940651159371347364294548678406209947745592190026400834893516100187365505369725695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (73102507949709007939719108782021130159564099848848711095503100524552415210174756438154268388043095983372107452375736735894264139336002235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-276104782779 : Int) * (38280978716039703475291693166876812942936639302441270229687801278332626443494090371145823280412540638059020352461202078582004 : Int) * (73102507949709007939719108782021130159564099848848711095503100524552415210174756438154268388043095983372107452375736735894264139336002235 : Int) = (-10569561312959664651184984335503641035461336516960821001172789808940148343489487139695413026171425738378795874597840217932107502758509116 : Int) * 1922918472773 * 38016436466122991485520472114802070097760285940651159371347364294548678406209947745592190026400834893516100187365505369725695 := rfl
  have hBridge22 : (q11EdgeS002G016082F02LogY * q11EdgeS002G016082F02LogH0) = N3.frac (-10569561312959664651184984335503641035461336516960821001172789808940148343489487139695413026171425738378795874597840217932107502758509116) (73102507949709007939719108782021130159564099848848711095503100524552415210174756438154268388043095983372107452375736735894264139336002235) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (73102507949709007939719108782021130159564099848848711095503100524552415210174756438154268388043095983372107452375736735894264139336002235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (73102507949709007939719108782021130159564099848848711095503100524552415210174756438154268388043095983372107452375736735894264139336002235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-10569561312959664651184984335503641035461336516960821001172789808940148343489487139695413026171425738378795874597840217932107502758509116 : Int) * (73102507949709007939719108782021130159564099848848711095503100524552415210174756438154268388043095983372107452375736735894264139336002235 : Int) = (-21139122625919329302369968671007282070922673033921642002345579617880296686978974279390826052342851476757591749195680435864215005517018232 : Int) * 1 * 73102507949709007939719108782021130159564099848848711095503100524552415210174756438154268388043095983372107452375736735894264139336002235 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G016082F02LogY * q11EdgeS002G016082F02LogH0)) = N3.frac (-21139122625919329302369968671007282070922673033921642002345579617880296686978974279390826052342851476757591749195680435864215005517018232) (73102507949709007939719108782021130159564099848848711095503100524552415210174756438154268388043095983372107452375736735894264139336002235) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1922918472773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2555821144409646127949192725558704068484444521468120794219896760159247735369778517463506454467399684771864426634341882086300189985866303491300266321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4914635691689137819045434626369584550527169659928725649427607683975151327569813361220189941185880264958095168183515996415338808313641780764854026005945487378133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (276104782779 : Int) * (196285019919145518711764044975995367524298766032952635604647853118741758037580934812802458989388097533025594200950742820444335748669641041 : Int) * (4914635691689137819045434626369584550527169659928725649427607683975151327569813361220189941185880264958095168183515996415338808313641780764854026005945487378133 : Int) = (54195232787547361587202891549999587219606781799826131009616836808138890796762861325120581967502056535484097465500906921717477122147375577857208432939 : Int) * 1922918472773 * 2555821144409646127949192725558704068484444521468120794219896760159247735369778517463506454467399684771864426634341882086300189985866303491300266321 := rfl
  have hBridge32 : ((-q11EdgeS002G016082F02LogY) * q11EdgeS002G016082F02LogP6) = N3.frac (54195232787547361587202891549999587219606781799826131009616836808138890796762861325120581967502056535484097465500906921717477122147375577857208432939) (4914635691689137819045434626369584550527169659928725649427607683975151327569813361220189941185880264958095168183515996415338808313641780764854026005945487378133) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1922918472773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1922918472773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3697615452931646742309529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-276104782779 : Int) * (-276104782779 : Int) * (3697615452931646742309529 : Int) = (76233851073438774962841 : Int) * 1922918472773 * 1922918472773 := rfl
  have hBridge37 : (q11EdgeS002G016082F02LogY * q11EdgeS002G016082F02LogY) = N3.frac (76233851073438774962841) (3697615452931646742309529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G016082F02LogY ^ 2) = (q11EdgeS002G016082F02LogY * q11EdgeS002G016082F02LogY) := pow_two q11EdgeS002G016082F02LogY
  have hBridge39 : (q11EdgeS002G016082F02LogY ^ 2) = N3.frac (76233851073438774962841) (3697615452931646742309529) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3697615452931646742309529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3697615452931646742309529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3697615452931646742309529 - (76233851073438774962841 : Int) * 1) * (3697615452931646742309529 : Int) = (3621381601858207967346688 : Int) * 1 * 3697615452931646742309529 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G016082F02LogY ^ 2)) = N3.frac (3621381601858207967346688) (3697615452931646742309529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4914635691689137819045434626369584550527169659928725649427607683975151327569813361220189941185880264958095168183515996415338808313641780764854026005945487378133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3697615452931646742309529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4813310497068537989315028470416922759937221164062742485528070915751041561779817303943784456399432691908480206833054613739627708514795829494511710708089567051776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3621381601858207967346688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (54195232787547361587202891549999587219606781799826131009616836808138890796762861325120581967502056535484097465500906921717477122147375577857208432939 : Int) * 3697615452931646742309529 * (4813310497068537989315028470416922759937221164062742485528070915751041561779817303943784456399432691908480206833054613739627708514795829494511710708089567051776 : Int) = (54195232787547361587202891549999587219606781799826131009616836808138890796762861325120581967502056535484097465500906921717477122147375577857208432939 : Int) * 4914635691689137819045434626369584550527169659928725649427607683975151327569813361220189941185880264958095168183515996415338808313641780764854026005945487378133 * (3621381601858207967346688 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G016082F02LogY) * q11EdgeS002G016082F02LogP6) / ((1 : Rat) - (q11EdgeS002G016082F02LogY ^ 2))) = N3.frac (54195232787547361587202891549999587219606781799826131009616836808138890796762861325120581967502056535484097465500906921717477122147375577857208432939) (4813310497068537989315028470416922759937221164062742485528070915751041561779817303943784456399432691908480206833054613739627708514795829494511710708089567051776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4813310497068537989315028470416922759937221164062742485528070915751041561779817303943784456399432691908480206833054613739627708514795829494511710708089567051776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2406655248534268994657514235208461379968610582031371242764035457875520780889908651971892228199716345954240103416527306869813854257397914747255855354044783525888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (54195232787547361587202891549999587219606781799826131009616836808138890796762861325120581967502056535484097465500906921717477122147375577857208432939 : Int) * (2406655248534268994657514235208461379968610582031371242764035457875520780889908651971892228199716345954240103416527306869813854257397914747255855354044783525888 : Int) = (54195232787547361587202891549999587219606781799826131009616836808138890796762861325120581967502056535484097465500906921717477122147375577857208432939 : Int) * 1 * 4813310497068537989315028470416922759937221164062742485528070915751041561779817303943784456399432691908480206833054613739627708514795829494511710708089567051776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G016082F02LogY) * q11EdgeS002G016082F02LogP6) / ((1 : Rat) - (q11EdgeS002G016082F02LogY ^ 2)))) = N3.frac (54195232787547361587202891549999587219606781799826131009616836808138890796762861325120581967502056535484097465500906921717477122147375577857208432939) (2406655248534268994657514235208461379968610582031371242764035457875520780889908651971892228199716345954240103416527306869813854257397914747255855354044783525888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS002G016082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G016082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G016082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G016082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((411703422499 : Int) * 1099511627776 - (823406844997 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G016082F02LogUp - q11EdgeS002G016082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (823406844997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (823406844997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (823406844997 : Int) = (1 : Int) * 1099511627776 * (823406844997 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G016082F02LogUp - q11EdgeS002G016082F02LogDown) / q11EdgeS002G016082F02LogDown) = N3.frac (1) (823406844997) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (73102507949709007939719108782021130159564099848848711095503100524552415210174756438154268388043095983372107452375736735894264139336002235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2406655248534268994657514235208461379968610582031371242764035457875520780889908651971892228199716345954240103416527306869813854257397914747255855354044783525888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (12033276242671344973287571176042306899843052910156856213820177289377603904449543259859461140998581729771200517082636534349069271286989573736279276770223917629440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-21139122625919329302369968671007282070922673033921642002345579617880296686978974279390826052342851476757591749195680435864215005517018232 : Int) * 2406655248534268994657514235208461379968610582031371242764035457875520780889908651971892228199716345954240103416527306869813854257397914747255855354044783525888 - (54195232787547361587202891549999587219606781799826131009616836808138890796762861325120581967502056535484097465500906921717477122147375577857208432939 : Int) * 73102507949709007939719108782021130159564099848848711095503100524552415210174756438154268388043095983372107452375736735894264139336002235) * (12033276242671344973287571176042306899843052910156856213820177289377603904449543259859461140998581729771200517082636534349069271286989573736279276770223917629440 : Int) = (-3479674080131377450580708603011349592333426859083440857556164062356782019515866467842492312990263034456185862354346066363034694412100895821232169008346876747223 : Int) * 73102507949709007939719108782021130159564099848848711095503100524552415210174756438154268388043095983372107452375736735894264139336002235 * 2406655248534268994657514235208461379968610582031371242764035457875520780889908651971892228199716345954240103416527306869813854257397914747255855354044783525888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G016082F02LogY * q11EdgeS002G016082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G016082F02LogY) * q11EdgeS002G016082F02LogP6) / ((1 : Rat) - (q11EdgeS002G016082F02LogY ^ 2))))) = N3.frac (-3479674080131377450580708603011349592333426859083440857556164062356782019515866467842492312990263034456185862354346066363034694412100895821232169008346876747223) (12033276242671344973287571176042306899843052910156856213820177289377603904449543259859461140998581729771200517082636534349069271286989573736279276770223917629440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G016082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (12033276242671344973287571176042306899843052910156856213820177289377603904449543259859461140998581729771200517082636534349069271286989573736279276770223917629440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (229516529897143268075705932160230768200741823390137790943530603206207349862089982220830176181766161532806406346943598448735604692210952257848344359783628800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3479674080131377450580708603011349592333426859083440857556164062356782019515866467842492312990263034456185862354346066363034694412100895821232169008346876747223 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 12033276242671344973287571176042306899843052910156856213820177289377603904449543259859461140998581729771200517082636534349069271286989573736279276770223917629440) * (229516529897143268075705932160230768200741823390137790943530603206207349862089982220830176181766161532806406346943598448735604692210952257848344359783628800000000000000000000 : Int) = (729074161956819489853682995684413462805127078052942501190126729718426893379340728275123694163420630229046938151779182589512908031373000751230020642878024817789271635874815173 : Int) * 12033276242671344973287571176042306899843052910156856213820177289377603904449543259859461140998581729771200517082636534349069271286989573736279276770223917629440 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G016082F02LogY * q11EdgeS002G016082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G016082F02LogY) * q11EdgeS002G016082F02LogP6) / ((1 : Rat) - (q11EdgeS002G016082F02LogY ^ 2))))) + ((q11EdgeS002G016082F02LogK : Rat) * L2.lo)) = N3.frac (729074161956819489853682995684413462805127078052942501190126729718426893379340728275123694163420630229046938151779182589512908031373000751230020642878024817789271635874815173) (229516529897143268075705932160230768200741823390137790943530603206207349862089982220830176181766161532806406346943598448735604692210952257848344359783628800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (73102507949709007939719108782021130159564099848848711095503100524552415210174756438154268388043095983372107452375736735894264139336002235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2406655248534268994657514235208461379968610582031371242764035457875520780889908651971892228199716345954240103416527306869813854257397914747255855354044783525888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (12033276242671344973287571176042306899843052910156856213820177289377603904449543259859461140998581729771200517082636534349069271286989573736279276770223917629440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-21139122625919329302369968671007282070922673033921642002345579617880296686978974279390826052342851476757591749195680435864215005517018232 : Int) * 2406655248534268994657514235208461379968610582031371242764035457875520780889908651971892228199716345954240103416527306869813854257397914747255855354044783525888 + (54195232787547361587202891549999587219606781799826131009616836808138890796762861325120581967502056535484097465500906921717477122147375577857208432939 : Int) * 73102507949709007939719108782021130159564099848848711095503100524552415210174756438154268388043095983372107452375736735894264139336002235) * (12033276242671344973287571176042306899843052910156856213820177289377603904449543259859461140998581729771200517082636534349069271286989573736279276770223917629440 : Int) = (-3479674079589425122705234987139320676833430986887373039557902752260613651434477559874863699739057214781165296999505091708025625194926124599758413229774792417833 : Int) * 73102507949709007939719108782021130159564099848848711095503100524552415210174756438154268388043095983372107452375736735894264139336002235 * 2406655248534268994657514235208461379968610582031371242764035457875520780889908651971892228199716345954240103416527306869813854257397914747255855354044783525888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G016082F02LogY * q11EdgeS002G016082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G016082F02LogY) * q11EdgeS002G016082F02LogP6) / ((1 : Rat) - (q11EdgeS002G016082F02LogY ^ 2))))) = N3.frac (-3479674079589425122705234987139320676833430986887373039557902752260613651434477559874863699739057214781165296999505091708025625194926124599758413229774792417833) (12033276242671344973287571176042306899843052910156856213820177289377603904449543259859461140998581729771200517082636534349069271286989573736279276770223917629440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (12033276242671344973287571176042306899843052910156856213820177289377603904449543259859461140998581729771200517082636534349069271286989573736279276770223917629440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (823406844997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (12033276242671344973287571176042306899843052910156856213820177289377603904449543259859461140998581729771200517082636534349069271286989573736279276770223917629440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-3479674079589425122705234987139320676833430986887373039557902752260613651434477559874863699739057214781165296999505091708025625194926124599758413229774792417833 : Int) * 823406844997 + (1 : Int) * 12033276242671344973287571176042306899843052910156856213820177289377603904449543259859461140998581729771200517082636534349069271286989573736279276770223917629440) * (12033276242671344973287571176042306899843052910156856213820177289377603904449543259859461140998581729771200517082636534349069271286989573736279276770223917629440 : Int) = (-3479674079574811112248818163200169646764134246962833132278008235552217984843312907965487069264740971961467179894065805654484311250044243986874225686282933494313 : Int) * 12033276242671344973287571176042306899843052910156856213820177289377603904449543259859461140998581729771200517082636534349069271286989573736279276770223917629440 * 823406844997 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G016082F02LogY * q11EdgeS002G016082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G016082F02LogY) * q11EdgeS002G016082F02LogP6) / ((1 : Rat) - (q11EdgeS002G016082F02LogY ^ 2))))) + ((q11EdgeS002G016082F02LogUp - q11EdgeS002G016082F02LogDown) / q11EdgeS002G016082F02LogDown)) = N3.frac (-3479674079574811112248818163200169646764134246962833132278008235552217984843312907965487069264740971961467179894065805654484311250044243986874225686282933494313) (12033276242671344973287571176042306899843052910156856213820177289377603904449543259859461140998581729771200517082636534349069271286989573736279276770223917629440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G016082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (12033276242671344973287571176042306899843052910156856213820177289377603904449543259859461140998581729771200517082636534349069271286989573736279276770223917629440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (229516529897143268075705932160230768200741823390137790943530603206207349862089982220830176181766161532806406346943598448735604692210952257848344359783628800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3479674079574811112248818163200169646764134246962833132278008235552217984843312907965487069264740971961467179894065805654484311250044243986874225686282933494313 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 12033276242671344973287571176042306899843052910156856213820177289377603904449543259859461140998581729771200517082636534349069271286989573736279276770223917629440) * (229516529897143268075705932160230768200741823390137790943530603206207349862089982220830176181766161532806406346943598448735604692210952257848344359783628800000000000000000000 : Int) = (729074161967435150299698483756323113043845692020853635142789599960647739855736420076650588985498758639272157652612182188157286421636936498493038100429959844369918081794827067 : Int) * 12033276242671344973287571176042306899843052910156856213820177289377603904449543259859461140998581729771200517082636534349069271286989573736279276770223917629440 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G016082F02LogY * q11EdgeS002G016082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G016082F02LogY) * q11EdgeS002G016082F02LogP6) / ((1 : Rat) - (q11EdgeS002G016082F02LogY ^ 2))))) + ((q11EdgeS002G016082F02LogUp - q11EdgeS002G016082F02LogDown) / q11EdgeS002G016082F02LogDown)) + ((q11EdgeS002G016082F02LogK : Rat) * L2.hi)) = N3.frac (729074161967435150299698483756323113043845692020853635142789599960647739855736420076650588985498758639272157652612182188157286421636936498493038100429959844369918081794827067) (229516529897143268075705932160230768200741823390137790943530603206207349862089982220830176181766161532806406346943598448735604692210952257848344359783628800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (229516529897143268075705932160230768200741823390137790943530603206207349862089982220830176181766161532806406346943598448735604692210952257848344359783628800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3492670087604 : Int) * 229516529897143268075705932160230768200741823390137790943530603206207349862089982220830176181766161532806406346943598448735604692210952257848344359783628800000000000000000000 ≤ (729074161956819489853682995684413462805127078052942501190126729718426893379340728275123694163420630229046938151779182589512908031373000751230020642878024817789271635874815173 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 144187493510212071445751544132942910706159625716988135155959762159226073756827818993034071089424508619606387913673393159971653335152339617052953446190462910144388628373045248 rfl
  have hInt115 : (729074161956819489853682995684413462805127078052942501190126729718426893379340728275123694163420630229046938151779182589512908031373000751230020642878024817789271635874815173 : Int) * 1099511627776 < ((3492670087604 : Int)+1) * 229516529897143268075705932160230768200741823390137790943530603206207349862089982220830176181766161532806406346943598448735604692210952257848344359783628800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85329036386931196629954388027287857494582197673149655787570841046981276105262163227796105092341652913200018433270205288763951357058612640795390913593165889855611371626954751 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G016082F02LogY * q11EdgeS002G016082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G016082F02LogY) * q11EdgeS002G016082F02LogP6) / ((1 : Rat) - (q11EdgeS002G016082F02LogY ^ 2))))) + ((q11EdgeS002G016082F02LogK : Rat) * L2.lo))) = N3.frac (3492670087604) 1099511627776 := root129_rdn_cert (3492670087604 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (229516529897143268075705932160230768200741823390137790943530603206207349862089982220830176181766161532806406346943598448735604692210952257848344359783628800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3492670087656 : Int)-1) * 229516529897143268075705932160230768200741823390137790943530603206207349862089982220830176181766161532806406346943598448735604692210952257848344359783628800000000000000000000 < (729074161967435150299698483756323113043845692020853635142789599960647739855736420076650588985498758639272157652612182188157286421636936498493038100429959844369918081794827067 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110886565671692862837240278737503956756867755626294186816413309185072284960692773796563957193632446574269240861785039105234397773829036025220456231501795202005820093593812991 rfl
  have hInt119 : (729074161967435150299698483756323113043845692020853635142789599960647739855736420076650588985498758639272157652612182188157286421636936498493038100429959844369918081794827067 : Int) * 1099511627776 ≤ (3492670087656 : Int) * 229516529897143268075705932160230768200741823390137790943530603206207349862089982220830176181766161532806406346943598448735604692210952257848344359783628800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 118629964225450405238465653422726811443874067763843604127117294021135064901397208424266218988133714958537165485158559343501206918381916232627888128281833597994179906406187008 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G016082F02LogY * q11EdgeS002G016082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G016082F02LogY) * q11EdgeS002G016082F02LogP6) / ((1 : Rat) - (q11EdgeS002G016082F02LogY ^ 2))))) + ((q11EdgeS002G016082F02LogUp - q11EdgeS002G016082F02LogDown) / q11EdgeS002G016082F02LogDown)) + ((q11EdgeS002G016082F02LogK : Rat) * L2.hi))) = N3.frac (3492670087656) 1099511627776 := root129_rup_cert (3492670087656 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G016082F02LogPositive.lo = N3.frac (873167521901) (274877906944) := rfl
  have hBridge122 : q11EdgeS002G016082F02LogPositive.hi = N3.frac (436583760957) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3492670087604 : Int) * 274877906944 = (873167521901 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G016082F02LogY * q11EdgeS002G016082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G016082F02LogY) * q11EdgeS002G016082F02LogP6) / ((1 : Rat) - (q11EdgeS002G016082F02LogY ^ 2))))) + ((q11EdgeS002G016082F02LogK : Rat) * L2.lo))) = q11EdgeS002G016082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3492670087656 : Int) * 137438953472 = (436583760957 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G016082F02LogY * q11EdgeS002G016082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G016082F02LogY) * q11EdgeS002G016082F02LogP6) / ((1 : Rat) - (q11EdgeS002G016082F02LogY ^ 2))))) + ((q11EdgeS002G016082F02LogUp - q11EdgeS002G016082F02LogDown) / q11EdgeS002G016082F02LogDown)) + ((q11EdgeS002G016082F02LogK : Rat) * L2.hi))) = q11EdgeS002G016082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G016082F02LogValue : QI := ⟨((873167521901 : Rat) / 274877906944), ((436583760957 : Rat) / 137438953472)⟩
theorem q11EdgeS002G016082F02LogValue_exact : logI q11EdgeS002G016082F02LogArgument = q11EdgeS002G016082F02LogValue := by
  refine q11LogI082_exact q11EdgeS002G016082F02LogArgument q11EdgeS002G016082F02LogK q11EdgeS002G016082F02LogPositive q11EdgeS002G016082F02LogValue q11EdgeS002G016082F02LogK_exact q11EdgeS002G016082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082F02LogArgument = N3.frac (147879271660926682606098040328279735309081) (6170817154591059718602667603752025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6170817154591059718602667603752025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6170817154591059718602667603752024999999 rfl
  have hInt7 : (0 : Int) * 6170817154591059718602667603752025000000 < (147879271660926682606098040328279735309081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 147879271660926682606098040328279735309080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G016082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G016082F02LogPositive.lo = N3.frac (873167521901) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G016082F02LogPositive.hi = N3.frac (436583760957) (137438953472) := rfl
  have hBridge11 : q11EdgeS002G016082F02LogValue.lo = N3.frac (873167521901) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G016082F02LogValue.hi = N3.frac (436583760957) (137438953472) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (873167521901 : Int) * 274877906944 = (873167521901 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G016082F02LogPositive.lo = q11EdgeS002G016082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (436583760957 : Int) * 137438953472 = (436583760957 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS002G016082F02LogPositive.hi = q11EdgeS002G016082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G016082F02AtanMagnitude : Rat := ((384321854030774180741 : Rat) / 13265902731250000000)
def q11EdgeS002G016082F02AtanReduced : Rat := ((13265902731250000000 : Rat) / 384321854030774180741)
def q11EdgeS002G016082F02AtanRatio : Rat := ((13265902731250000000 : Rat) / 384321854030774180741)
def q11EdgeS002G016082F02AtanDown : Rat := ((37952601843 : Rat) / 1099511627776)
def q11EdgeS002G016082F02AtanUp : Rat := ((9488150461 : Rat) / 274877906944)
def q11EdgeS002G016082F02AtanIndex : Nat := 0
theorem q11EdgeS002G016082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G016082F02AtanArgument = q11EdgeS002G016082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G016082F02AtanArgument = N3.frac (384321854030774180741) (13265902731250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13265902731250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13265902731249999999 rfl
  have hInt5 : (0 : Int) * 13265902731250000000 ≤ (384321854030774180741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 384321854030774180741 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G016082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G016082F02AtanMagnitude = N3.frac (384321854030774180741) (13265902731250000000) := rfl
  have hInt8 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (384321854030774180741 : Int) * 13265902731250000000 = (384321854030774180741 : Int) * 13265902731250000000 := rfl
  have hBridge11 : q11EdgeS002G016082F02AtanArgument = q11EdgeS002G016082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G016082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G016082F02AtanMagnitude = q11EdgeS002G016082F02AtanReduced := by
  have hBridge1 : q11EdgeS002G016082F02AtanMagnitude = N3.frac (384321854030774180741) (13265902731250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13265902731250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13265902731249999999 rfl
  have hInt5 : (1 : Int) * 13265902731250000000 < (384321854030774180741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 371055951299524180740 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G016082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (384321854030774180741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (384321854030774180741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 13265902731250000000 * (384321854030774180741 : Int) = (13265902731250000000 : Int) * 1 * (384321854030774180741 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G016082F02AtanMagnitude) = N3.frac (13265902731250000000) (384321854030774180741) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G016082F02AtanReduced = N3.frac (13265902731250000000) (384321854030774180741) := rfl
  have hInt14 : (384321854030774180741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (384321854030774180741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (13265902731250000000 : Int) * 384321854030774180741 = (13265902731250000000 : Int) * 384321854030774180741 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G016082F02AtanMagnitude) = q11EdgeS002G016082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G016082F02AtanIndex_exact : atIdx q11EdgeS002G016082F02AtanReduced = q11EdgeS002G016082F02AtanIndex := by
  have hBridge1 : q11EdgeS002G016082F02AtanReduced = N3.frac (13265902731250000000) (384321854030774180741) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (384321854030774180741 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384321854030774180740 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (13265902731250000000 : Int) * 8 < (1 : Int) * 384321854030774180741 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 278194632180774180740 rfl
  have hBridge13 : q11EdgeS002G016082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G016082F02AtanIndex]
theorem q11EdgeS002G016082F02AtanRatio_exact : (q11EdgeS002G016082F02AtanReduced - (q11EdgeS002G016082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G016082F02AtanReduced * ((q11EdgeS002G016082F02AtanIndex : Rat) / 4)) = q11EdgeS002G016082F02AtanRatio := by
  have hBridge1 : q11EdgeS002G016082F02AtanReduced = N3.frac (13265902731250000000) (384321854030774180741) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G016082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G016082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G016082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G016082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (384321854030774180741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (384321854030774180741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((13265902731250000000 : Int) * 1 - (0 : Int) * 384321854030774180741) * (384321854030774180741 : Int) = (13265902731250000000 : Int) * 384321854030774180741 * 1 := rfl
  have hBridge16 : (q11EdgeS002G016082F02AtanReduced - ((q11EdgeS002G016082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (13265902731250000000) (384321854030774180741) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (384321854030774180741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13265902731250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 384321854030774180741 * 1 := rfl
  have hBridge22 : (q11EdgeS002G016082F02AtanReduced * ((q11EdgeS002G016082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G016082F02AtanReduced * ((q11EdgeS002G016082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (384321854030774180741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (384321854030774180741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (13265902731250000000 : Int) * 1 * (384321854030774180741 : Int) = (13265902731250000000 : Int) * 384321854030774180741 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G016082F02AtanReduced - ((q11EdgeS002G016082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G016082F02AtanReduced * ((q11EdgeS002G016082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (13265902731250000000) (384321854030774180741) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G016082F02AtanRatio = N3.frac (13265902731250000000) (384321854030774180741) := rfl
  have hInt35 : (384321854030774180741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (384321854030774180741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (13265902731250000000 : Int) * 384321854030774180741 = (13265902731250000000 : Int) * 384321854030774180741 := rfl
  have hBridge38 : ((q11EdgeS002G016082F02AtanReduced - ((q11EdgeS002G016082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G016082F02AtanReduced * ((q11EdgeS002G016082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G016082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G016082F02AtanDown_exact : rdn q11EdgeS002G016082F02AtanRatio = q11EdgeS002G016082F02AtanDown := by
  have hBridge1 : q11EdgeS002G016082F02AtanRatio = N3.frac (13265902731250000000) (384321854030774180741) := rfl
  have hInt2 : 0 < (384321854030774180741 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (37952601843 : Int) * 384321854030774180741 ≤ (13265902731250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 361234612492308294337 rfl
  have hInt4 : (13265902731250000000 : Int) * 1099511627776 < ((37952601843 : Int)+1) * 384321854030774180741 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23087241538465886403 rfl
  have hBridge5 : (rdn q11EdgeS002G016082F02AtanRatio) = N3.frac (37952601843) 1099511627776 := root129_rdn_cert (37952601843 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G016082F02AtanDown = N3.frac (37952601843) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37952601843 : Int) * 1099511627776 = (37952601843 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G016082F02AtanRatio) = q11EdgeS002G016082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G016082F02AtanUp_exact : rup q11EdgeS002G016082F02AtanRatio = q11EdgeS002G016082F02AtanUp := by
  have hBridge1 : q11EdgeS002G016082F02AtanRatio = N3.frac (13265902731250000000) (384321854030774180741) := rfl
  have hInt2 : 0 < (384321854030774180741 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((37952601844 : Int)-1) * 384321854030774180741 < (13265902731250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 361234612492308294336 rfl
  have hInt4 : (13265902731250000000 : Int) * 1099511627776 ≤ (37952601844 : Int) * 384321854030774180741 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23087241538465886404 rfl
  have hBridge5 : (rup q11EdgeS002G016082F02AtanRatio) = N3.frac (37952601844) 1099511627776 := root129_rup_cert (37952601844 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G016082F02AtanUp = N3.frac (9488150461) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37952601844 : Int) * 274877906944 = (9488150461 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G016082F02AtanRatio) = q11EdgeS002G016082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G016082F02AtanH0 : Rat := ((993771645039813492661945855709885450144456438798593504476398330635178555752366426355847277418400344104036786004632102850437 : Rat) / (385 * 2 ^ 400))
def q11EdgeS002G016082F02AtanH1 : Rat := ((821767621429352725224271336134640070246444005303353356683375416497859501423693161766177452641420681 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS002G016082F02AtanH2 : Rat := ((135931548097837308965364260859063115119686489294494564081131415145227250357 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G016082F02AtanH3 : Rat := ((16061634430732371300788125636463539789444850407671 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G016082F02AtanH4 : Rat := ((13285220415881041338798095 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G016082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G016082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G016082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G016082F02AtanP1 : Rat := ((1440399986653286996649 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G016082F02AtanP2 : Rat := ((2074752121550789358081187193818670537229201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G016082F02AtanP3 : Rat := ((2988472928190635871948147188895881727721713131959674063431947449 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G016082F02AtanP4 : Rat := ((4304596365879501419109712158122135821761994063438765810775019102172734580554407098401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G016082F02AtanP5 : Rat := ((6200340547960621553424228946546871495162565047033432062694895057559815131706314101320914393041275900258249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G016082F02AtanP6 : Rat := ((8930970442528313468881767023222719880254132600052745136229252222513355975249848597718329987205629951714491133955209172697607601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G016082F02AtanH6_exact : hsum (-q11EdgeS002G016082F02AtanDown ^ 2) 6 0 = q11EdgeS002G016082F02AtanH6 := by
  have hBridge1 : q11EdgeS002G016082F02AtanDown = N3.frac (37952601843) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37952601843 : Int) * (37952601843 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1440399986653286996649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G016082F02AtanDown * q11EdgeS002G016082F02AtanDown) = N3.frac (1440399986653286996649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F02AtanDown ^ 2) = (q11EdgeS002G016082F02AtanDown * q11EdgeS002G016082F02AtanDown) := pow_two q11EdgeS002G016082F02AtanDown
  have hBridge8 : (q11EdgeS002G016082F02AtanDown ^ 2) = N3.frac (1440399986653286996649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082F02AtanDown ^ 2)) = N3.frac (-1440399986653286996649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1440399986653286996649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G016082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G016082F02AtanH5_exact : hsum (-q11EdgeS002G016082F02AtanDown ^ 2) 5 1 = q11EdgeS002G016082F02AtanH5 := by
  have hBridge1 : q11EdgeS002G016082F02AtanDown = N3.frac (37952601843) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37952601843 : Int) * (37952601843 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1440399986653286996649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G016082F02AtanDown * q11EdgeS002G016082F02AtanDown) = N3.frac (1440399986653286996649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F02AtanDown ^ 2) = (q11EdgeS002G016082F02AtanDown * q11EdgeS002G016082F02AtanDown) := pow_two q11EdgeS002G016082F02AtanDown
  have hBridge8 : (q11EdgeS002G016082F02AtanDown ^ 2) = N3.frac (1440399986653286996649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082F02AtanDown ^ 2)) = N3.frac (-1440399986653286996649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1440399986653286996649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1440399986653286996649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G016082F02AtanDown ^ 2)) * q11EdgeS002G016082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G016082F02AtanDown ^ 2)) * q11EdgeS002G016082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G016082F02AtanDown ^ 2)) * q11EdgeS002G016082F02AtanH6)) = q11EdgeS002G016082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082F02AtanDown ^ 2) 5 0 q11EdgeS002G016082F02AtanH6 q11EdgeS002G016082F02AtanH5 q11EdgeS002G016082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_290b769ac5c993bc : q11EdgeS002G016082F02AtanH4 = N3.frac (13285220415881041338798095) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G016082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F02AtanH4_exact : hsum (-q11EdgeS002G016082F02AtanDown ^ 2) 4 2 = q11EdgeS002G016082F02AtanH4 := by
  have hBridge1 : q11EdgeS002G016082F02AtanDown = N3.frac (37952601843) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37952601843 : Int) * (37952601843 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1440399986653286996649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G016082F02AtanDown * q11EdgeS002G016082F02AtanDown) = N3.frac (1440399986653286996649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F02AtanDown ^ 2) = (q11EdgeS002G016082F02AtanDown * q11EdgeS002G016082F02AtanDown) := pow_two q11EdgeS002G016082F02AtanDown
  have hBridge8 : (q11EdgeS002G016082F02AtanDown ^ 2) = N3.frac (1440399986653286996649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082F02AtanDown ^ 2)) = N3.frac (-1440399986653286996649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1440399986653286996649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082F02AtanH4 = N3.frac (13285220415881041338798095) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_290b769ac5c993bc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1440399986653286996649 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1440399986653286996649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G016082F02AtanDown ^ 2)) * q11EdgeS002G016082F02AtanH5) = N3.frac (-1440399986653286996649) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1440399986653286996649 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13285220415881041338798095 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G016082F02AtanDown ^ 2)) * q11EdgeS002G016082F02AtanH5)) = N3.frac (13285220415881041338798095) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13285220415881041338798095 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13285220415881041338798095 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G016082F02AtanDown ^ 2)) * q11EdgeS002G016082F02AtanH5)) = q11EdgeS002G016082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082F02AtanDown ^ 2) 4 1 q11EdgeS002G016082F02AtanH5 q11EdgeS002G016082F02AtanH4 q11EdgeS002G016082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e302b4923418f6df : q11EdgeS002G016082F02AtanH3 = N3.frac (16061634430732371300788125636463539789444850407671) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G016082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F02AtanH3_exact : hsum (-q11EdgeS002G016082F02AtanDown ^ 2) 3 3 = q11EdgeS002G016082F02AtanH3 := by
  have hBridge1 : q11EdgeS002G016082F02AtanDown = N3.frac (37952601843) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37952601843 : Int) * (37952601843 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1440399986653286996649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G016082F02AtanDown * q11EdgeS002G016082F02AtanDown) = N3.frac (1440399986653286996649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F02AtanDown ^ 2) = (q11EdgeS002G016082F02AtanDown * q11EdgeS002G016082F02AtanDown) := pow_two q11EdgeS002G016082F02AtanDown
  have hBridge8 : (q11EdgeS002G016082F02AtanDown ^ 2) = N3.frac (1440399986653286996649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082F02AtanDown ^ 2)) = N3.frac (-1440399986653286996649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1440399986653286996649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082F02AtanH3 = N3.frac (16061634430732371300788125636463539789444850407671) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e302b4923418f6df
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082F02AtanH4 = N3.frac (13285220415881041338798095) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_290b769ac5c993bc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1440399986653286996649 : Int) * (13285220415881041338798095 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-2126225701080114207486789059367632395772509295 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082F02AtanDown ^ 2)) * q11EdgeS002G016082F02AtanH4) = N3.frac (-2126225701080114207486789059367632395772509295) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-2126225701080114207486789059367632395772509295 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16061634430732371300788125636463539789444850407671 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G016082F02AtanDown ^ 2)) * q11EdgeS002G016082F02AtanH4)) = N3.frac (16061634430732371300788125636463539789444850407671) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16061634430732371300788125636463539789444850407671 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16061634430732371300788125636463539789444850407671 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G016082F02AtanDown ^ 2)) * q11EdgeS002G016082F02AtanH4)) = q11EdgeS002G016082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082F02AtanDown ^ 2) 3 2 q11EdgeS002G016082F02AtanH4 q11EdgeS002G016082F02AtanH3 q11EdgeS002G016082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8ecadfc9ffe28c6a : q11EdgeS002G016082F02AtanH2 = N3.frac (135931548097837308965364260859063115119686489294494564081131415145227250357) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G016082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F02AtanH2_exact : hsum (-q11EdgeS002G016082F02AtanDown ^ 2) 2 4 = q11EdgeS002G016082F02AtanH2 := by
  have hBridge1 : q11EdgeS002G016082F02AtanDown = N3.frac (37952601843) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37952601843 : Int) * (37952601843 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1440399986653286996649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G016082F02AtanDown * q11EdgeS002G016082F02AtanDown) = N3.frac (1440399986653286996649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F02AtanDown ^ 2) = (q11EdgeS002G016082F02AtanDown * q11EdgeS002G016082F02AtanDown) := pow_two q11EdgeS002G016082F02AtanDown
  have hBridge8 : (q11EdgeS002G016082F02AtanDown ^ 2) = N3.frac (1440399986653286996649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082F02AtanDown ^ 2)) = N3.frac (-1440399986653286996649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1440399986653286996649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082F02AtanH2 = N3.frac (135931548097837308965364260859063115119686489294494564081131415145227250357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8ecadfc9ffe28c6a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082F02AtanH3 = N3.frac (16061634430732371300788125636463539789444850407671) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e302b4923418f6df
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1440399986653286996649 : Int) * (16061634430732371300788125636463539789444850407671 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-23135178019656882509929339628322119805954152985619138846452470860894479 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082F02AtanDown ^ 2)) * q11EdgeS002G016082F02AtanH3) = N3.frac (-23135178019656882509929339628322119805954152985619138846452470860894479) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-23135178019656882509929339628322119805954152985619138846452470860894479 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135931548097837308965364260859063115119686489294494564081131415145227250357 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G016082F02AtanDown ^ 2)) * q11EdgeS002G016082F02AtanH3)) = N3.frac (135931548097837308965364260859063115119686489294494564081131415145227250357) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135931548097837308965364260859063115119686489294494564081131415145227250357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135931548097837308965364260859063115119686489294494564081131415145227250357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G016082F02AtanDown ^ 2)) * q11EdgeS002G016082F02AtanH3)) = q11EdgeS002G016082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082F02AtanDown ^ 2) 2 3 q11EdgeS002G016082F02AtanH3 q11EdgeS002G016082F02AtanH2 q11EdgeS002G016082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_50b2da367d023430 : q11EdgeS002G016082F02AtanH1 = N3.frac (821767621429352725224271336134640070246444005303353356683375416497859501423693161766177452641420681) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G016082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F02AtanH1_exact : hsum (-q11EdgeS002G016082F02AtanDown ^ 2) 1 5 = q11EdgeS002G016082F02AtanH1 := by
  have hBridge1 : q11EdgeS002G016082F02AtanDown = N3.frac (37952601843) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37952601843 : Int) * (37952601843 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1440399986653286996649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G016082F02AtanDown * q11EdgeS002G016082F02AtanDown) = N3.frac (1440399986653286996649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F02AtanDown ^ 2) = (q11EdgeS002G016082F02AtanDown * q11EdgeS002G016082F02AtanDown) := pow_two q11EdgeS002G016082F02AtanDown
  have hBridge8 : (q11EdgeS002G016082F02AtanDown ^ 2) = N3.frac (1440399986653286996649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082F02AtanDown ^ 2)) = N3.frac (-1440399986653286996649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1440399986653286996649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082F02AtanH1 = N3.frac (821767621429352725224271336134640070246444005303353356683375416497859501423693161766177452641420681) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_50b2da367d023430
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082F02AtanH2 = N3.frac (135931548097837308965364260859063115119686489294494564081131415145227250357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8ecadfc9ffe28c6a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1440399986653286996649 : Int) * (135931548097837308965364260859063115119686489294494564081131415145227250357 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-195795800065885499270673580212497958532411934652653248745200837898364333951149997554316943053693 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082F02AtanDown ^ 2)) * q11EdgeS002G016082F02AtanH2) = N3.frac (-195795800065885499270673580212497958532411934652653248745200837898364333951149997554316943053693) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-195795800065885499270673580212497958532411934652653248745200837898364333951149997554316943053693 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821767621429352725224271336134640070246444005303353356683375416497859501423693161766177452641420681 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G016082F02AtanDown ^ 2)) * q11EdgeS002G016082F02AtanH2)) = N3.frac (821767621429352725224271336134640070246444005303353356683375416497859501423693161766177452641420681) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821767621429352725224271336134640070246444005303353356683375416497859501423693161766177452641420681 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821767621429352725224271336134640070246444005303353356683375416497859501423693161766177452641420681 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G016082F02AtanDown ^ 2)) * q11EdgeS002G016082F02AtanH2)) = q11EdgeS002G016082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082F02AtanDown ^ 2) 1 4 q11EdgeS002G016082F02AtanH2 q11EdgeS002G016082F02AtanH1 q11EdgeS002G016082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_269bc71abf1a8a8d : q11EdgeS002G016082F02AtanH0 = N3.frac (993771645039813492661945855709885450144456438798593504476398330635178555752366426355847277418400344104036786004632102850437) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G016082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F02AtanH0_exact : hsum (-q11EdgeS002G016082F02AtanDown ^ 2) 0 6 = q11EdgeS002G016082F02AtanH0 := by
  have hBridge1 : q11EdgeS002G016082F02AtanDown = N3.frac (37952601843) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37952601843 : Int) * (37952601843 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1440399986653286996649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G016082F02AtanDown * q11EdgeS002G016082F02AtanDown) = N3.frac (1440399986653286996649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082F02AtanDown ^ 2) = (q11EdgeS002G016082F02AtanDown * q11EdgeS002G016082F02AtanDown) := pow_two q11EdgeS002G016082F02AtanDown
  have hBridge8 : (q11EdgeS002G016082F02AtanDown ^ 2) = N3.frac (1440399986653286996649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082F02AtanDown ^ 2)) = N3.frac (-1440399986653286996649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1440399986653286996649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082F02AtanH0 = N3.frac (993771645039813492661945855709885450144456438798593504476398330635178555752366426355847277418400344104036786004632102850437) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_269bc71abf1a8a8d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082F02AtanH1 = N3.frac (821767621429352725224271336134640070246444005303353356683375416497859501423693161766177452641420681) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_50b2da367d023430
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1440399986653286996649 : Int) * (821767621429352725224271336134640070246444005303353356683375416497859501423693161766177452641420681 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-394558023646314355583025511274121472480291440657547963405521632970778724117433576566183594452720998785935204875682099323 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082F02AtanDown ^ 2)) * q11EdgeS002G016082F02AtanH1) = N3.frac (-394558023646314355583025511274121472480291440657547963405521632970778724117433576566183594452720998785935204875682099323) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-394558023646314355583025511274121472480291440657547963405521632970778724117433576566183594452720998785935204875682099323 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993771645039813492661945855709885450144456438798593504476398330635178555752366426355847277418400344104036786004632102850437 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G016082F02AtanDown ^ 2)) * q11EdgeS002G016082F02AtanH1)) = N3.frac (993771645039813492661945855709885450144456438798593504476398330635178555752366426355847277418400344104036786004632102850437) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993771645039813492661945855709885450144456438798593504476398330635178555752366426355847277418400344104036786004632102850437 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993771645039813492661945855709885450144456438798593504476398330635178555752366426355847277418400344104036786004632102850437 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G016082F02AtanDown ^ 2)) * q11EdgeS002G016082F02AtanH1)) = q11EdgeS002G016082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082F02AtanDown ^ 2) 0 5 q11EdgeS002G016082F02AtanH1 q11EdgeS002G016082F02AtanH0 q11EdgeS002G016082F02AtanH1_exact hBridge33
theorem q11EdgeS002G016082F02AtanP0_exact : (q11EdgeS002G016082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G016082F02AtanP0 := by
  have hBridge1 : q11EdgeS002G016082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G016082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_87326b4b049295c4 : q11EdgeS002G016082F02AtanP1 = N3.frac (1440399986653286996649) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G016082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F02AtanP1_exact : (q11EdgeS002G016082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G016082F02AtanP1 := by
  have hBridge1 : q11EdgeS002G016082F02AtanP1 = N3.frac (1440399986653286996649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_87326b4b049295c4
  have hBridge2 : q11EdgeS002G016082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G016082F02AtanDown = N3.frac (37952601843) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37952601843 : Int) * (37952601843 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1440399986653286996649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G016082F02AtanDown * q11EdgeS002G016082F02AtanDown) = N3.frac (1440399986653286996649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082F02AtanDown ^ 2) = (q11EdgeS002G016082F02AtanDown * q11EdgeS002G016082F02AtanDown) := pow_two q11EdgeS002G016082F02AtanDown
  have hBridge10 : (q11EdgeS002G016082F02AtanDown ^ 2) = N3.frac (1440399986653286996649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1440399986653286996649 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1440399986653286996649 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082F02AtanP0 * (q11EdgeS002G016082F02AtanDown ^ 2)) = N3.frac (1440399986653286996649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1440399986653286996649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1440399986653286996649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082F02AtanP0 * (q11EdgeS002G016082F02AtanDown ^ 2)) = q11EdgeS002G016082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082F02AtanDown ^ 2) 0 q11EdgeS002G016082F02AtanP0 q11EdgeS002G016082F02AtanP1 q11EdgeS002G016082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_afa11647d689a89d : q11EdgeS002G016082F02AtanP2 = N3.frac (2074752121550789358081187193818670537229201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G016082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F02AtanP2_exact : (q11EdgeS002G016082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G016082F02AtanP2 := by
  have hBridge1 : q11EdgeS002G016082F02AtanP2 = N3.frac (2074752121550789358081187193818670537229201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_afa11647d689a89d
  have hBridge2 : q11EdgeS002G016082F02AtanP1 = N3.frac (1440399986653286996649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_87326b4b049295c4
  have hBridge3 : q11EdgeS002G016082F02AtanDown = N3.frac (37952601843) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37952601843 : Int) * (37952601843 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1440399986653286996649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G016082F02AtanDown * q11EdgeS002G016082F02AtanDown) = N3.frac (1440399986653286996649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082F02AtanDown ^ 2) = (q11EdgeS002G016082F02AtanDown * q11EdgeS002G016082F02AtanDown) := pow_two q11EdgeS002G016082F02AtanDown
  have hBridge10 : (q11EdgeS002G016082F02AtanDown ^ 2) = N3.frac (1440399986653286996649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1440399986653286996649 : Int) * (1440399986653286996649 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2074752121550789358081187193818670537229201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082F02AtanP1 * (q11EdgeS002G016082F02AtanDown ^ 2)) = N3.frac (2074752121550789358081187193818670537229201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2074752121550789358081187193818670537229201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2074752121550789358081187193818670537229201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082F02AtanP1 * (q11EdgeS002G016082F02AtanDown ^ 2)) = q11EdgeS002G016082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082F02AtanDown ^ 2) 1 q11EdgeS002G016082F02AtanP1 q11EdgeS002G016082F02AtanP2 q11EdgeS002G016082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b6668b0e1c609fe6 : q11EdgeS002G016082F02AtanP3 = N3.frac (2988472928190635871948147188895881727721713131959674063431947449) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G016082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F02AtanP3_exact : (q11EdgeS002G016082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G016082F02AtanP3 := by
  have hBridge1 : q11EdgeS002G016082F02AtanP3 = N3.frac (2988472928190635871948147188895881727721713131959674063431947449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b6668b0e1c609fe6
  have hBridge2 : q11EdgeS002G016082F02AtanP2 = N3.frac (2074752121550789358081187193818670537229201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_afa11647d689a89d
  have hBridge3 : q11EdgeS002G016082F02AtanDown = N3.frac (37952601843) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37952601843 : Int) * (37952601843 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1440399986653286996649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G016082F02AtanDown * q11EdgeS002G016082F02AtanDown) = N3.frac (1440399986653286996649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082F02AtanDown ^ 2) = (q11EdgeS002G016082F02AtanDown * q11EdgeS002G016082F02AtanDown) := pow_two q11EdgeS002G016082F02AtanDown
  have hBridge10 : (q11EdgeS002G016082F02AtanDown ^ 2) = N3.frac (1440399986653286996649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2074752121550789358081187193818670537229201 : Int) * (1440399986653286996649 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2988472928190635871948147188895881727721713131959674063431947449 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082F02AtanP2 * (q11EdgeS002G016082F02AtanDown ^ 2)) = N3.frac (2988472928190635871948147188895881727721713131959674063431947449) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2988472928190635871948147188895881727721713131959674063431947449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2988472928190635871948147188895881727721713131959674063431947449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082F02AtanP2 * (q11EdgeS002G016082F02AtanDown ^ 2)) = q11EdgeS002G016082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082F02AtanDown ^ 2) 2 q11EdgeS002G016082F02AtanP2 q11EdgeS002G016082F02AtanP3 q11EdgeS002G016082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8a2b04e2d9651918 : q11EdgeS002G016082F02AtanP4 = N3.frac (4304596365879501419109712158122135821761994063438765810775019102172734580554407098401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G016082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F02AtanP4_exact : (q11EdgeS002G016082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G016082F02AtanP4 := by
  have hBridge1 : q11EdgeS002G016082F02AtanP4 = N3.frac (4304596365879501419109712158122135821761994063438765810775019102172734580554407098401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8a2b04e2d9651918
  have hBridge2 : q11EdgeS002G016082F02AtanP3 = N3.frac (2988472928190635871948147188895881727721713131959674063431947449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b6668b0e1c609fe6
  have hBridge3 : q11EdgeS002G016082F02AtanDown = N3.frac (37952601843) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37952601843 : Int) * (37952601843 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1440399986653286996649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G016082F02AtanDown * q11EdgeS002G016082F02AtanDown) = N3.frac (1440399986653286996649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082F02AtanDown ^ 2) = (q11EdgeS002G016082F02AtanDown * q11EdgeS002G016082F02AtanDown) := pow_two q11EdgeS002G016082F02AtanDown
  have hBridge10 : (q11EdgeS002G016082F02AtanDown ^ 2) = N3.frac (1440399986653286996649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2988472928190635871948147188895881727721713131959674063431947449 : Int) * (1440399986653286996649 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (4304596365879501419109712158122135821761994063438765810775019102172734580554407098401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082F02AtanP3 * (q11EdgeS002G016082F02AtanDown ^ 2)) = N3.frac (4304596365879501419109712158122135821761994063438765810775019102172734580554407098401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4304596365879501419109712158122135821761994063438765810775019102172734580554407098401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (4304596365879501419109712158122135821761994063438765810775019102172734580554407098401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082F02AtanP3 * (q11EdgeS002G016082F02AtanDown ^ 2)) = q11EdgeS002G016082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082F02AtanDown ^ 2) 3 q11EdgeS002G016082F02AtanP3 q11EdgeS002G016082F02AtanP4 q11EdgeS002G016082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_afacc5ff540dd715 : q11EdgeS002G016082F02AtanP5 = N3.frac (6200340547960621553424228946546871495162565047033432062694895057559815131706314101320914393041275900258249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G016082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F02AtanP5_exact : (q11EdgeS002G016082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G016082F02AtanP5 := by
  have hBridge1 : q11EdgeS002G016082F02AtanP5 = N3.frac (6200340547960621553424228946546871495162565047033432062694895057559815131706314101320914393041275900258249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_afacc5ff540dd715
  have hBridge2 : q11EdgeS002G016082F02AtanP4 = N3.frac (4304596365879501419109712158122135821761994063438765810775019102172734580554407098401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8a2b04e2d9651918
  have hBridge3 : q11EdgeS002G016082F02AtanDown = N3.frac (37952601843) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37952601843 : Int) * (37952601843 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1440399986653286996649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G016082F02AtanDown * q11EdgeS002G016082F02AtanDown) = N3.frac (1440399986653286996649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082F02AtanDown ^ 2) = (q11EdgeS002G016082F02AtanDown * q11EdgeS002G016082F02AtanDown) := pow_two q11EdgeS002G016082F02AtanDown
  have hBridge10 : (q11EdgeS002G016082F02AtanDown ^ 2) = N3.frac (1440399986653286996649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4304596365879501419109712158122135821761994063438765810775019102172734580554407098401 : Int) * (1440399986653286996649 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (6200340547960621553424228946546871495162565047033432062694895057559815131706314101320914393041275900258249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082F02AtanP4 * (q11EdgeS002G016082F02AtanDown ^ 2)) = N3.frac (6200340547960621553424228946546871495162565047033432062694895057559815131706314101320914393041275900258249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6200340547960621553424228946546871495162565047033432062694895057559815131706314101320914393041275900258249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (6200340547960621553424228946546871495162565047033432062694895057559815131706314101320914393041275900258249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082F02AtanP4 * (q11EdgeS002G016082F02AtanDown ^ 2)) = q11EdgeS002G016082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082F02AtanDown ^ 2) 4 q11EdgeS002G016082F02AtanP4 q11EdgeS002G016082F02AtanP5 q11EdgeS002G016082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_72f3891d4ff77335 : q11EdgeS002G016082F02AtanP6 = N3.frac (8930970442528313468881767023222719880254132600052745136229252222513355975249848597718329987205629951714491133955209172697607601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G016082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F02AtanP6_exact : (q11EdgeS002G016082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G016082F02AtanP6 := by
  have hBridge1 : q11EdgeS002G016082F02AtanP6 = N3.frac (8930970442528313468881767023222719880254132600052745136229252222513355975249848597718329987205629951714491133955209172697607601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_72f3891d4ff77335
  have hBridge2 : q11EdgeS002G016082F02AtanP5 = N3.frac (6200340547960621553424228946546871495162565047033432062694895057559815131706314101320914393041275900258249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_afacc5ff540dd715
  have hBridge3 : q11EdgeS002G016082F02AtanDown = N3.frac (37952601843) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37952601843 : Int) * (37952601843 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1440399986653286996649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G016082F02AtanDown * q11EdgeS002G016082F02AtanDown) = N3.frac (1440399986653286996649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082F02AtanDown ^ 2) = (q11EdgeS002G016082F02AtanDown * q11EdgeS002G016082F02AtanDown) := pow_two q11EdgeS002G016082F02AtanDown
  have hBridge10 : (q11EdgeS002G016082F02AtanDown ^ 2) = N3.frac (1440399986653286996649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6200340547960621553424228946546871495162565047033432062694895057559815131706314101320914393041275900258249 : Int) * (1440399986653286996649 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (8930970442528313468881767023222719880254132600052745136229252222513355975249848597718329987205629951714491133955209172697607601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082F02AtanP5 * (q11EdgeS002G016082F02AtanDown ^ 2)) = N3.frac (8930970442528313468881767023222719880254132600052745136229252222513355975249848597718329987205629951714491133955209172697607601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8930970442528313468881767023222719880254132600052745136229252222513355975249848597718329987205629951714491133955209172697607601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (8930970442528313468881767023222719880254132600052745136229252222513355975249848597718329987205629951714491133955209172697607601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082F02AtanP5 * (q11EdgeS002G016082F02AtanDown ^ 2)) = q11EdgeS002G016082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082F02AtanDown ^ 2) 5 q11EdgeS002G016082F02AtanP5 q11EdgeS002G016082F02AtanP6 q11EdgeS002G016082F02AtanP5_exact hBridge19
def q11EdgeS002G016082F02AtanSeries : QI := ⟨((45596111652872318229709032386400959701583201839764332488979121817291493015269063495336912976211880052604807801652364831285799849914821839481267098259339308081 : Rat) / (385 * 2 ^ 520)), ((45596111654074191441657169800344145282041892651438127480954398311399092418181522003814647729216236289355902620227588157349838004319864408265775410405385999311 : Rat) / (385 * 2 ^ 520))⟩
def q11EdgeS002G016082F02AtanShifted : QI := ⟨((45596111652872318229709032386400959701583201839764332488979121817291493015269063495336912976211880052604807801652364831285799849914821839481267098259339308081 : Rat) / (385 * 2 ^ 520)), ((45596111654074191441657169800344145282041892651438127480954398311399092418181522003814647729216236289355902620227588157349838004319864408265775410405385999311 : Rat) / (385 * 2 ^ 520))⟩
def q11EdgeS002G016082F02AtanPositive : QI := ⟨((38722413749221289853113853691408469620033568681047973846103917277946956053796839775413268996969903008366494429565269967239424559078643062130022737722323698839791034132891821 : Rat) / (7343292236328125 * 2 ^ 520)), ((38722413749244213765516111709173875225943464965738633101391032527017992027526061683752651551348881741179739410810537326691284717123827062043147551290358327915787480784926547 : Rat) / (7343292236328125 * 2 ^ 520))⟩
def q11EdgeS002G016082F02AtanValue : QI := ⟨((1689171286709 : Rat) / 1099511627776), ((1689171286711 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_7786ec787032a1a4 : q11EdgeS002G016082F02AtanSeries.lo = N3.frac (45596111652872318229709032386400959701583201839764332488979121817291493015269063495336912976211880052604807801652364831285799849914821839481267098259339308081) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G016082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_94d89c12808cb840 : q11EdgeS002G016082F02AtanSeries.hi = N3.frac (45596111654074191441657169800344145282041892651438127480954398311399092418181522003814647729216236289355902620227588157349838004319864408265775410405385999311) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G016082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F02AtanSeries_exact : atser q11EdgeS002G016082F02AtanRatio = q11EdgeS002G016082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G016082F02AtanRatio q11EdgeS002G016082F02AtanDown q11EdgeS002G016082F02AtanUp q11EdgeS002G016082F02AtanH0 q11EdgeS002G016082F02AtanP6 q11EdgeS002G016082F02AtanSeries
    q11EdgeS002G016082F02AtanDown_exact q11EdgeS002G016082F02AtanUp_exact q11EdgeS002G016082F02AtanH0_exact q11EdgeS002G016082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082F02AtanDown = N3.frac (37952601843) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G016082F02AtanUp = N3.frac (9488150461) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G016082F02AtanH0 = N3.frac (993771645039813492661945855709885450144456438798593504476398330635178555752366426355847277418400344104036786004632102850437) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_269bc71abf1a8a8d
  have hBridge7 : q11EdgeS002G016082F02AtanP6 = N3.frac (8930970442528313468881767023222719880254132600052745136229252222513355975249848597718329987205629951714491133955209172697607601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_72f3891d4ff77335
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (37952601843 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37952601843 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G016082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (37952601843 : Int) * (993771645039813492661945855709885450144456438798593504476398330635178555752366426355847277418400344104036786004632102850437 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (37716219567059167369978033259381210608471382055380716543798784033266801015681340284524253154776113181754700708259196953178460839555391 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G016082F02AtanDown * q11EdgeS002G016082F02AtanH0) = N3.frac (37716219567059167369978033259381210608471382055380716543798784033266801015681340284524253154776113181754700708259196953178460839555391) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (37952601843 : Int) * (8930970442528313468881767023222719880254132600052745136229252222513355975249848597718329987205629951714491133955209172697607601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (338953565276878595338763874274659222326805732225128196954463603970672240078382466275235656267302557725415397220355631527173727519403408643 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G016082F02AtanDown * q11EdgeS002G016082F02AtanP6) = N3.frac (338953565276878595338763874274659222326805732225128196954463603970672240078382466275235656267302557725415397220355631527173727519403408643) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (338953565276878595338763874274659222326805732225128196954463603970672240078382466275235656267302557725415397220355631527173727519403408643 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (26073351175144507333751067251896863255908133248086784381112584920820941544490958944248896635946350594262722863104279348244132886107954511 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G016082F02AtanDown * q11EdgeS002G016082F02AtanP6) / (13 : Rat)) = N3.frac (26073351175144507333751067251896863255908133248086784381112584920820941544490958944248896635946350594262722863104279348244132886107954511) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : ((37716219567059167369978033259381210608471382055380716543798784033266801015681340284524253154776113181754700708259196953178460839555391 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (26073351175144507333751067251896863255908133248086784381112584920820941544490958944248896635946350594262722863104279348244132886107954511 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (45596111652872318229709032386400959701583201839764332488979121817291493015269063495336912976211880052604807801652364831285799849914821839481267098259339308081 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G016082F02AtanDown * q11EdgeS002G016082F02AtanH0) - ((q11EdgeS002G016082F02AtanDown * q11EdgeS002G016082F02AtanP6) / (13 : Rat))) = N3.frac (45596111652872318229709032386400959701583201839764332488979121817291493015269063495336912976211880052604807801652364831285799849914821839481267098259339308081) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt37 : ((37716219567059167369978033259381210608471382055380716543798784033266801015681340284524253154776113181754700708259196953178460839555391 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (26073351175144507333751067251896863255908133248086784381112584920820941544490958944248896635946350594262722863104279348244132886107954511 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (45596111652872318249785512791262230348571523623724917196028384418318316988725753884369037965469918439676458211331054788868096454505116937629249420562464281551 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G016082F02AtanDown * q11EdgeS002G016082F02AtanH0) + ((q11EdgeS002G016082F02AtanDown * q11EdgeS002G016082F02AtanP6) / (13 : Rat))) = N3.frac (45596111652872318249785512791262230348571523623724917196028384418318316988725753884369037965469918439676458211331054788868096454505116937629249420562464281551) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((9488150461 : Int) * 1099511627776 - (37952601843 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G016082F02AtanUp - q11EdgeS002G016082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt47 : ((45596111652872318249785512791262230348571523623724917196028384418318316988725753884369037965469918439676458211331054788868096454505116937629249420562464281551 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 520 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (45596111654074191441657169800344145282041892651438127480954398311399092418181522003814647729216236289355902620227588157349838004319864408265775410405385999311 : Int) * ((385 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G016082F02AtanDown * q11EdgeS002G016082F02AtanH0) + ((q11EdgeS002G016082F02AtanDown * q11EdgeS002G016082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G016082F02AtanUp - q11EdgeS002G016082F02AtanDown)) = N3.frac (45596111654074191441657169800344145282041892651438127480954398311399092418181522003814647729216236289355902620227588157349838004319864408265775410405385999311) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G016082F02AtanSeries.lo = N3.frac (45596111652872318229709032386400959701583201839764332488979121817291493015269063495336912976211880052604807801652364831285799849914821839481267098259339308081) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7786ec787032a1a4
  have hBridge52 : q11EdgeS002G016082F02AtanSeries.hi = N3.frac (45596111654074191441657169800344145282041892651438127480954398311399092418181522003814647729216236289355902620227588157349838004319864408265775410405385999311) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_94d89c12808cb840
  have hInt53 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt54 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (45596111652872318229709032386400959701583201839764332488979121817291493015269063495336912976211880052604807801652364831285799849914821839481267098259339308081 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (45596111652872318229709032386400959701583201839764332488979121817291493015269063495336912976211880052604807801652364831285799849914821839481267098259339308081 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G016082F02AtanDown * q11EdgeS002G016082F02AtanH0) - ((q11EdgeS002G016082F02AtanDown * q11EdgeS002G016082F02AtanP6) / (13 : Rat))) = q11EdgeS002G016082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt58 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (45596111654074191441657169800344145282041892651438127480954398311399092418181522003814647729216236289355902620227588157349838004319864408265775410405385999311 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (45596111654074191441657169800344145282041892651438127480954398311399092418181522003814647729216236289355902620227588157349838004319864408265775410405385999311 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G016082F02AtanDown * q11EdgeS002G016082F02AtanH0) + ((q11EdgeS002G016082F02AtanDown * q11EdgeS002G016082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G016082F02AtanUp - q11EdgeS002G016082F02AtanDown)) = q11EdgeS002G016082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b9f08023cc5ba0af : q11EdgeS002G016082F02AtanShifted.lo = N3.frac (45596111652872318229709032386400959701583201839764332488979121817291493015269063495336912976211880052604807801652364831285799849914821839481267098259339308081) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G016082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f47ad61507e883da : q11EdgeS002G016082F02AtanShifted.hi = N3.frac (45596111654074191441657169800344145282041892651438127480954398311399092418181522003814647729216236289355902620227588157349838004319864408265775410405385999311) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G016082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F02AtanShifted_exact : atanS q11EdgeS002G016082F02AtanReduced = q11EdgeS002G016082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G016082F02AtanReduced q11EdgeS002G016082F02AtanRatio q11EdgeS002G016082F02AtanIndex q11EdgeS002G016082F02AtanSeries q11EdgeS002G016082F02AtanShifted
    q11EdgeS002G016082F02AtanIndex_exact q11EdgeS002G016082F02AtanRatio_exact q11EdgeS002G016082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082F02AtanSeries.lo = N3.frac (45596111652872318229709032386400959701583201839764332488979121817291493015269063495336912976211880052604807801652364831285799849914821839481267098259339308081) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7786ec787032a1a4
  have hBridge5 : q11EdgeS002G016082F02AtanSeries.hi = N3.frac (45596111654074191441657169800344145282041892651438127480954398311399092418181522003814647729216236289355902620227588157349838004319864408265775410405385999311) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_94d89c12808cb840
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt8 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt9 : ((0 : Int) * ((385 * 2 ^ 520 : Nat) : Int) + (45596111652872318229709032386400959701583201839764332488979121817291493015269063495336912976211880052604807801652364831285799849914821839481267098259339308081 : Int) * 1) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (45596111652872318229709032386400959701583201839764332488979121817291493015269063495336912976211880052604807801652364831285799849914821839481267098259339308081 : Int) * 1 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G016082F02AtanSeries.lo) = N3.frac (45596111652872318229709032386400959701583201839764332488979121817291493015269063495336912976211880052604807801652364831285799849914821839481267098259339308081) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt13 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : ((0 : Int) * ((385 * 2 ^ 520 : Nat) : Int) + (45596111654074191441657169800344145282041892651438127480954398311399092418181522003814647729216236289355902620227588157349838004319864408265775410405385999311 : Int) * 1) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (45596111654074191441657169800344145282041892651438127480954398311399092418181522003814647729216236289355902620227588157349838004319864408265775410405385999311 : Int) * 1 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G016082F02AtanSeries.hi) = N3.frac (45596111654074191441657169800344145282041892651438127480954398311399092418181522003814647729216236289355902620227588157349838004319864408265775410405385999311) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G016082F02AtanShifted.lo = N3.frac (45596111652872318229709032386400959701583201839764332488979121817291493015269063495336912976211880052604807801652364831285799849914821839481267098259339308081) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b9f08023cc5ba0af
  have hBridge17 : q11EdgeS002G016082F02AtanShifted.hi = N3.frac (45596111654074191441657169800344145282041892651438127480954398311399092418181522003814647729216236289355902620227588157349838004319864408265775410405385999311) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f47ad61507e883da
  have hInt18 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt19 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt20 : (45596111652872318229709032386400959701583201839764332488979121817291493015269063495336912976211880052604807801652364831285799849914821839481267098259339308081 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (45596111652872318229709032386400959701583201839764332488979121817291493015269063495336912976211880052604807801652364831285799849914821839481267098259339308081 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G016082F02AtanSeries.lo) = q11EdgeS002G016082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt24 : (45596111654074191441657169800344145282041892651438127480954398311399092418181522003814647729216236289355902620227588157349838004319864408265775410405385999311 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (45596111654074191441657169800344145282041892651438127480954398311399092418181522003814647729216236289355902620227588157349838004319864408265775410405385999311 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G016082F02AtanSeries.hi) = q11EdgeS002G016082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G016082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_73a1619e18704906 : q11EdgeS002G016082F02AtanPositive.lo = N3.frac (38722413749221289853113853691408469620033568681047973846103917277946956053796839775413268996969903008366494429565269967239424559078643062130022737722323698839791034132891821) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G016082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_10f8d93b262acb7a : q11EdgeS002G016082F02AtanPositive.hi = N3.frac (38722413749244213765516111709173875225943464965738633101391032527017992027526061683752651551348881741179739410810537326691284717123827062043147551290358327915787480784926547) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G016082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082F02AtanPositive_exact : atanP q11EdgeS002G016082F02AtanMagnitude = q11EdgeS002G016082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G016082F02AtanMagnitude q11EdgeS002G016082F02AtanReduced q11EdgeS002G016082F02AtanShifted q11EdgeS002G016082F02AtanPositive
    q11EdgeS002G016082F02AtanReduced_exact q11EdgeS002G016082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082F02AtanMagnitude = N3.frac (384321854030774180741) (13265902731250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13265902731250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13265902731249999999 rfl
  have hInt7 : (1 : Int) * 13265902731250000000 < (384321854030774180741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 371055951299524180740 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G016082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G016082F02AtanShifted.lo = N3.frac (45596111652872318229709032386400959701583201839764332488979121817291493015269063495336912976211880052604807801652364831285799849914821839481267098259339308081) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b9f08023cc5ba0af
  have hBridge24 : q11EdgeS002G016082F02AtanShifted.hi = N3.frac (45596111654074191441657169800344145282041892651438127480954398311399092418181522003814647729216236289355902620227588157349838004319864408265775410405385999311) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f47ad61507e883da
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt33 : ((157079632679489661923 : Int) * ((385 * 2 ^ 520 : Nat) : Int) - (45596111654074191441657169800344145282041892651438127480954398311399092418181522003814647729216236289355902620227588157349838004319864408265775410405385999311 : Int) * 100000000000000000000) * (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) = (38722413749221289853113853691408469620033568681047973846103917277946956053796839775413268996969903008366494429565269967239424559078643062130022737722323698839791034132891821 : Int) * 100000000000000000000 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G016082F02AtanShifted.hi) = N3.frac (38722413749221289853113853691408469620033568681047973846103917277946956053796839775413268996969903008366494429565269967239424559078643062130022737722323698839791034132891821) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt42 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt43 : ((314159265358979323847 : Int) * ((385 * 2 ^ 520 : Nat) : Int) - (45596111652872318229709032386400959701583201839764332488979121817291493015269063495336912976211880052604807801652364831285799849914821839481267098259339308081 : Int) * 200000000000000000000) * (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) = (38722413749244213765516111709173875225943464965738633101391032527017992027526061683752651551348881741179739410810537326691284717123827062043147551290358327915787480784926547 : Int) * 200000000000000000000 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G016082F02AtanShifted.lo) = N3.frac (38722413749244213765516111709173875225943464965738633101391032527017992027526061683752651551348881741179739410810537326691284717123827062043147551290358327915787480784926547) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G016082F02AtanPositive.lo = N3.frac (38722413749221289853113853691408469620033568681047973846103917277946956053796839775413268996969903008366494429565269967239424559078643062130022737722323698839791034132891821) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73a1619e18704906
  have hBridge46 : q11EdgeS002G016082F02AtanPositive.hi = N3.frac (38722413749244213765516111709173875225943464965738633101391032527017992027526061683752651551348881741179739410810537326691284717123827062043147551290358327915787480784926547) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_10f8d93b262acb7a
  have hInt47 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt48 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt49 : (38722413749221289853113853691408469620033568681047973846103917277946956053796839775413268996969903008366494429565269967239424559078643062130022737722323698839791034132891821 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) = (38722413749221289853113853691408469620033568681047973846103917277946956053796839775413268996969903008366494429565269967239424559078643062130022737722323698839791034132891821 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G016082F02AtanShifted.hi) = q11EdgeS002G016082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt52 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt53 : (38722413749244213765516111709173875225943464965738633101391032527017992027526061683752651551348881741179739410810537326691284717123827062043147551290358327915787480784926547 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) = (38722413749244213765516111709173875225943464965738633101391032527017992027526061683752651551348881741179739410810537326691284717123827062043147551290358327915787480784926547 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G016082F02AtanShifted.lo) = q11EdgeS002G016082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G016082F02AtanValue_exact : atanI q11EdgeS002G016082F02AtanArgument = q11EdgeS002G016082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G016082F02AtanArgument q11EdgeS002G016082F02AtanMagnitude q11EdgeS002G016082F02AtanPositive q11EdgeS002G016082F02AtanValue
    q11EdgeS002G016082F02AtanMagnitude_exact q11EdgeS002G016082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082F02AtanArgument = N3.frac (384321854030774180741) (13265902731250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13265902731250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13265902731249999999 rfl
  have hInt7 : (0 : Int) * 13265902731250000000 ≤ (384321854030774180741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 384321854030774180741 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G016082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G016082F02AtanPositive.lo = N3.frac (38722413749221289853113853691408469620033568681047973846103917277946956053796839775413268996969903008366494429565269967239424559078643062130022737722323698839791034132891821) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73a1619e18704906
  have hBridge10 : q11EdgeS002G016082F02AtanPositive.hi = N3.frac (38722413749244213765516111709173875225943464965738633101391032527017992027526061683752651551348881741179739410810537326691284717123827062043147551290358327915787480784926547) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_10f8d93b262acb7a
  have hInt11 : 0 < ((7343292236328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt12 : (1689171286709 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) ≤ (38722413749221289853113853691408469620033568681047973846103917277946956053796839775413268996969903008366494429565269967239424559078643062130022737722323698839791034132891821 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5734692177709429461687798279569803090027957000848517350104249189991025973153763099452280270793028632507351504257794997350508456618876246455536632812245779146262809826820096 rfl
  have hInt13 : (38722413749221289853113853691408469620033568681047973846103917277946956053796839775413268996969903008366494429565269967239424559078643062130022737722323698839791034132891821 : Int) * 1099511627776 < ((1689171286709 : Int)+1) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 19470415503090862937413762386002710382040186753683081528917094344349204259162230973148899440116433377554475963524417549420464418784441280055093029625949420853737190173179903 rfl
  have hBridge14 : (rdn q11EdgeS002G016082F02AtanPositive.lo) = N3.frac (1689171286709) 1099511627776 := root129_rdn_cert (1689171286709 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((7343292236328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt16 : ((1689171286711 : Int)-1) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) < (38722413749244213765516111709173875225943464965738633101391032527017992027526061683752651551348881741179739410810537326691284717123827062043147551290358327915787480784926547 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5734692737310284673774481468862919185521279649612940216489340985320749236993350438858843871860339764092029923711643933960417483126065072791192506859282446716909856564969471 rfl
  have hInt17 : (38722413749244213765516111709173875225943464965738633101391032527017992027526061683752651551348881741179739410810537326691284717123827062043147551290358327915787480784926547 : Int) * 1099511627776 ≤ (1689171286711 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 19470414943490007725327079196709594286546864104918658662532002549019480995322643633742335839049122245969797544070568612810555392277252453719437155578912753283090143435030528 rfl
  have hBridge18 : (rup q11EdgeS002G016082F02AtanPositive.hi) = N3.frac (1689171286711) 1099511627776 := root129_rup_cert (1689171286711 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G016082F02AtanValue.lo = N3.frac (1689171286709) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G016082F02AtanValue.hi = N3.frac (1689171286711) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1689171286709 : Int) * 1099511627776 = (1689171286709 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G016082F02AtanPositive.lo) = q11EdgeS002G016082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1689171286711 : Int) * 1099511627776 = (1689171286711 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G016082F02AtanPositive.hi) = q11EdgeS002G016082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G016082F02 : EV := ⟨⟨((1724895376657 : Rat) / 549755813888), ((3449790753443 : Rat) / 1099511627776)⟩, ⟨((873167521901 : Rat) / 549755813888), ((436583760957 : Rat) / 274877906944)⟩, ⟨((1689171286709 : Rat) / 1099511627776), ((1689171286711 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G016082F02AtU_exact : edge q11EdgeS002G016082F02U q11EdgeS002G016082Y = q11EdgeS002G016082F02 := by
  refine q11Edge082_exact q11EdgeS002G016082F02U q11EdgeS002G016082Y q11EdgeS002G016082F02LogArgument q11EdgeS002G016082F02AtanArgument q11EdgeS002G016082F02LogValue q11EdgeS002G016082F02AtanValue q11EdgeS002G016082F02
    q11EdgeS002G016082F02LogArgument_exact q11EdgeS002G016082F02AtanArgument_exact q11EdgeS002G016082F02LogValue_exact q11EdgeS002G016082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082F02U = N3.frac (384321854030774180741) (78554548910875045000) := rfl
  have hBridge5 : q11EdgeS002G016082Y = N3.frac (2653180546250000) (15710909782175009) := rfl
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
  have hInt17 : 0 < (78554548910875045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78554548910875044999 rfl
  have hInt18 : (0 : Int) * 78554548910875045000 ≤ (384321854030774180741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 384321854030774180741 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G016082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15710909782175009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15710909782175008 rfl
  have hInt22 : (0 : Int) * 15710909782175009 ≤ (2653180546250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2653180546250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G016082F02LogValue.lo = N3.frac (873167521901) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G016082F02LogValue.hi = N3.frac (436583760957) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (873167521901 : Int) * (549755813888 : Int) = (873167521901 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F02LogValue.lo) = N3.frac (873167521901) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (436583760957 : Int) * (274877906944 : Int) = (436583760957 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F02LogValue.hi) = N3.frac (436583760957) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G016082F02AtanValue.lo = N3.frac (1689171286709) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G016082F02AtanValue.hi = N3.frac (1689171286711) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((873167521901 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (323411708013 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F02LogValue.lo) - (1 : Rat)) = N3.frac (323411708013) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (43185819971102814338243624960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (384321854030774180741 : Int) * (323411708013 : Int) * (43185819971102814338243624960000 : Int) = (124294187238815546458147579977633 : Int) * 78554548910875045000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G016082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F02LogValue.lo) - (1 : Rat))) = N3.frac (124294187238815546458147579977633) (43185819971102814338243624960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1079645499277570358456090624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2653180546250000 : Int) * (1689171286709 : Int) * (1079645499277570358456090624 : Int) = (280104774823774999049453125 : Int) * 15710909782175009 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G016082Y * q11EdgeS002G016082F02AtanValue.lo) = N3.frac (280104774823774999049453125) (1079645499277570358456090624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (43185819971102814338243624960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1079645499277570358456090624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (43185819971102814338243624960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((124294187238815546458147579977633 : Int) * 1079645499277570358456090624 + (280104774823774999049453125 : Int) * 43185819971102814338243624960000) * (43185819971102814338243624960000 : Int) = (135498378231766546420125704977633 : Int) * 43185819971102814338243624960000 * 1079645499277570358456090624 := rfl
  have hBridge57 : ((q11EdgeS002G016082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082F02AtanValue.lo)) = N3.frac (135498378231766546420125704977633) (43185819971102814338243624960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((436583760957 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (161705854013 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F02LogValue.hi) - (1 : Rat)) = N3.frac (161705854013) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (21592909985551407169121812480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (384321854030774180741 : Int) * (161705854013 : Int) * (21592909985551407169121812480000 : Int) = (62147093621905865280273822163633 : Int) * 78554548910875045000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS002G016082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F02LogValue.hi) - (1 : Rat))) = N3.frac (62147093621905865280273822163633) (21592909985551407169121812480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1079645499277570358456090624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2653180546250000 : Int) * (1689171286711 : Int) * (1079645499277570358456090624 : Int) = (280104774824106646617734375 : Int) * 15710909782175009 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G016082Y * q11EdgeS002G016082F02AtanValue.hi) = N3.frac (280104774824106646617734375) (1079645499277570358456090624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (21592909985551407169121812480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1079645499277570358456090624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (21592909985551407169121812480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((62147093621905865280273822163633 : Int) * 1079645499277570358456090624 + (280104774824106646617734375 : Int) * 21592909985551407169121812480000) * (21592909985551407169121812480000 : Int) = (67749189118387998212628509663633 : Int) * 21592909985551407169121812480000 * 1079645499277570358456090624 := rfl
  have hBridge77 : ((q11EdgeS002G016082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082F02AtanValue.hi)) = N3.frac (67749189118387998212628509663633) (21592909985551407169121812480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (43185819971102814338243624960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3449790753314 : Int) * 43185819971102814338243624960000 ≤ (135498378231766546420125704977633 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24196459139324096080312384094208 rfl
  have hInt80 : (135498378231766546420125704977633 : Int) * 1099511627776 < ((3449790753314 : Int)+1) * 43185819971102814338243624960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18989360831778718257931240865791 rfl
  have hBridge81 : (rdn ((q11EdgeS002G016082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082F02AtanValue.lo))) = N3.frac (3449790753314) 1099511627776 := root129_rdn_cert (3449790753314 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (21592909985551407169121812480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3449790753443 : Int)-1) * 21592909985551407169121812480000 < (67749189118387998212628509663633 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2180016121293426990227503710207 rfl
  have hInt84 : (67749189118387998212628509663633 : Int) * 1099511627776 ≤ (3449790753443 : Int) * 21592909985551407169121812480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19412893864257980178894308769792 rfl
  have hBridge85 : (rup ((q11EdgeS002G016082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082F02AtanValue.hi))) = N3.frac (3449790753443) 1099511627776 := root129_rup_cert (3449790753443 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G016082F02.g.lo = N3.frac (1724895376657) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3449790753314 : Int) * 549755813888 = (1724895376657 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G016082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082F02AtanValue.lo))) = q11EdgeS002G016082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G016082F02.g.hi = N3.frac (3449790753443) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3449790753443 : Int) * 1099511627776 = (3449790753443 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G016082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082F02AtanValue.hi))) = q11EdgeS002G016082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G016082F02.l.lo = N3.frac (873167521901) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (873167521901 : Int) * 549755813888 = (873167521901 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F02LogValue.lo) = q11EdgeS002G016082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G016082F02.l.hi = N3.frac (436583760957) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (436583760957 : Int) * 274877906944 = (436583760957 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082F02LogValue.hi) = q11EdgeS002G016082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G016082F02.a.lo = N3.frac (1689171286709) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1689171286709 : Int) * 1099511627776 = (1689171286709 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G016082F02AtanValue.lo = q11EdgeS002G016082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G016082F02.a.hi = N3.frac (1689171286711) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1689171286711 : Int) * 1099511627776 = (1689171286711 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G016082F02AtanValue.hi = q11EdgeS002G016082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G016082F02_exact : edge (q11EdgeS002G016082X + frequencyEdge 2) q11EdgeS002G016082Y = q11EdgeS002G016082F02 := by
  rw [q11EdgeS002G016082F02U_exact]
  exact q11EdgeS002G016082F02AtU_exact

end Li2Lean.P0.Q11Data
end
