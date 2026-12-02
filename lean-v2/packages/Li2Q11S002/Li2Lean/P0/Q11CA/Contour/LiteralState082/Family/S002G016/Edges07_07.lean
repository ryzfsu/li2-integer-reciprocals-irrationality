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
def q11EdgeS002G016082P07U : Rat := ((12445201778606517827 : Rat) / 9819318613859380625)
def q11EdgeS002G016082P07LogArgument : Rat := ((157632800048902494289283595748968801929 : Rat) / 96419018040485308103166681308625390625)
def q11EdgeS002G016082P07AtanArgument : Rat := ((12445201778606517827 : Rat) / 1658237841406250000)
theorem q11EdgeS002G016082P07U_exact : q11EdgeS002G016082X - pinnedEdge 7 = q11EdgeS002G016082P07U := by
  have hBridge1 : q11EdgeS002G016082X = N3.frac (187935481753586568241) (78554548910875045000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9819318613859380625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187935481753586568241 : Int) * 32 - (36 : Int) * 78554548910875045000) * (9819318613859380625 : Int) = (12445201778606517827 : Int) * 78554548910875045000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G016082X - pinnedEdge 7) = N3.frac (12445201778606517827) (9819318613859380625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G016082P07U = N3.frac (12445201778606517827) (9819318613859380625) := rfl
  have hInt9 : (9819318613859380625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9819318613859380625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12445201778606517827 : Int) * 9819318613859380625 = (12445201778606517827 : Int) * 9819318613859380625 := rfl
  have hBridge12 : (q11EdgeS002G016082X - pinnedEdge 7) = q11EdgeS002G016082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G016082P07LogArgument_exact : q11EdgeS002G016082P07U ^ 2 + q11EdgeS002G016082Y ^ 2 = q11EdgeS002G016082P07LogArgument := by
  have hBridge1 : q11EdgeS002G016082P07U = N3.frac (12445201778606517827) (9819318613859380625) := rfl
  have hInt2 : (9819318613859380625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (9819318613859380625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (96419018040485308103166681308625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12445201778606517827 : Int) * (12445201778606517827 : Int) * (96419018040485308103166681308625390625 : Int) = (154883047310230834762306056686468801929 : Int) * 9819318613859380625 * 9819318613859380625 := rfl
  have hBridge6 : (q11EdgeS002G016082P07U * q11EdgeS002G016082P07U) = N3.frac (154883047310230834762306056686468801929) (96419018040485308103166681308625390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P07U ^ 2) = (q11EdgeS002G016082P07U * q11EdgeS002G016082P07U) := pow_two q11EdgeS002G016082P07U
  have hBridge8 : (q11EdgeS002G016082P07U ^ 2) = N3.frac (154883047310230834762306056686468801929) (96419018040485308103166681308625390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082Y = N3.frac (2653180546250000) (15710909782175009) := rfl
  have hInt10 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (246832686183642388744106704150081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2653180546250000 : Int) * (2653180546250000 : Int) * (246832686183642388744106704150081 : Int) = (7039367010999448389062500000000 : Int) * 15710909782175009 * 15710909782175009 := rfl
  have hBridge14 : (q11EdgeS002G016082Y * q11EdgeS002G016082Y) = N3.frac (7039367010999448389062500000000) (246832686183642388744106704150081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G016082Y ^ 2) = (q11EdgeS002G016082Y * q11EdgeS002G016082Y) := pow_two q11EdgeS002G016082Y
  have hBridge16 : (q11EdgeS002G016082Y ^ 2) = N3.frac (7039367010999448389062500000000) (246832686183642388744106704150081) := hBridge15.trans hBridge14
  have hInt17 : (96419018040485308103166681308625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (246832686183642388744106704150081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (96419018040485308103166681308625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((154883047310230834762306056686468801929 : Int) * 246832686183642388744106704150081 + (7039367010999448389062500000000 : Int) * 96419018040485308103166681308625390625) * (96419018040485308103166681308625390625 : Int) = (157632800048902494289283595748968801929 : Int) * 96419018040485308103166681308625390625 * 246832686183642388744106704150081 := rfl
  have hBridge21 : ((q11EdgeS002G016082P07U ^ 2) + (q11EdgeS002G016082Y ^ 2)) = N3.frac (157632800048902494289283595748968801929) (96419018040485308103166681308625390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G016082P07LogArgument = N3.frac (157632800048902494289283595748968801929) (96419018040485308103166681308625390625) := rfl
  have hInt23 : (96419018040485308103166681308625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (96419018040485308103166681308625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (157632800048902494289283595748968801929 : Int) * 96419018040485308103166681308625390625 = (157632800048902494289283595748968801929 : Int) * 96419018040485308103166681308625390625 := rfl
  have hBridge26 : ((q11EdgeS002G016082P07U ^ 2) + (q11EdgeS002G016082Y ^ 2)) = q11EdgeS002G016082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G016082P07AtanArgument_exact : q11EdgeS002G016082P07U / q11EdgeS002G016082Y = q11EdgeS002G016082P07AtanArgument := by
  have hBridge1 : q11EdgeS002G016082P07U = N3.frac (12445201778606517827) (9819318613859380625) := rfl
  have hBridge2 : q11EdgeS002G016082Y = N3.frac (2653180546250000) (15710909782175009) := rfl
  have hInt3 : (9819318613859380625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1658237841406250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2653180546250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12445201778606517827 : Int) * 15710909782175009 * (1658237841406250000 : Int) = (12445201778606517827 : Int) * 9819318613859380625 * (2653180546250000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G016082P07U / q11EdgeS002G016082Y) = N3.frac (12445201778606517827) (1658237841406250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G016082P07AtanArgument = N3.frac (12445201778606517827) (1658237841406250000) := rfl
  have hInt10 : (1658237841406250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1658237841406250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12445201778606517827 : Int) * 1658237841406250000 = (12445201778606517827 : Int) * 1658237841406250000 := rfl
  have hBridge13 : (q11EdgeS002G016082P07U / q11EdgeS002G016082Y) = q11EdgeS002G016082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G016082P07LogK : Int := 1
def q11EdgeS002G016082P07LogDown : Rat := ((449390328005 : Rat) / 549755813888)
def q11EdgeS002G016082P07LogUp : Rat := ((898780656011 : Rat) / 1099511627776)
def q11EdgeS002G016082P07LogY : Rat := ((-100365485883 : Rat) / 999146141893)
theorem q11EdgeS002G016082P07LogK_exact : logRed q11EdgeS002G016082P07LogArgument = q11EdgeS002G016082P07LogK := by
  have hBridge1 : q11EdgeS002G016082P07LogArgument = N3.frac (157632800048902494289283595748968801929) (96419018040485308103166681308625390625) := rfl
  have hInt2 : (96419018040485308103166681308625390625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (28610006129462803384754787619263199919 : Int) * 157632800048902494289283595748968801929 + (-46773711942490813540854464957758864614 : Int) * 96419018040485308103166681308625390625 = 1 := rfl
  have hBridge4 : q11EdgeS002G016082P07LogArgument.num = (157632800048902494289283595748968801929 : Int) ∧ q11EdgeS002G016082P07LogArgument.den = (96419018040485308103166681308625390625 : Nat) := N3.canonical hInt2 (28610006129462803384754787619263199919) (-46773711942490813540854464957758864614) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 126 ≤ 157632800048902494289283595748968801929 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (157632800048902494289283595748968801929 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 157632800048902494289283595748968801929 = 126 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 126 ≤ 96419018040485308103166681308625390625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (96419018040485308103166681308625390625 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 96419018040485308103166681308625390625 = 126 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (96419018040485308103166681308625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (96419018040485308103166681308625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (157632800048902494289283595748968801929 : Int) * 1 * (96419018040485308103166681308625390625 : Int) = (157632800048902494289283595748968801929 : Int) * 96419018040485308103166681308625390625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G016082P07LogArgument / pow2z (0 : Int)) = N3.frac (157632800048902494289283595748968801929) (96419018040485308103166681308625390625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (96419018040485308103166681308625390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96419018040485308103166681308625390624 rfl
  have hInt41 : (4 : Int) * 96419018040485308103166681308625390625 < (157632800048902494289283595748968801929 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87222327984766250455184062012404843286 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G016082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (126 : Int) - 126 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G016082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G016082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 157632800048902494289283595748968801929 : Int) - (Nat.log2 96419018040485308103166681308625390625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G016082P07LogArgument (0) he hBridge42
theorem q11EdgeS002G016082P07LogDown_exact : rdn (q11EdgeS002G016082P07LogArgument / pow2z q11EdgeS002G016082P07LogK) = q11EdgeS002G016082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G016082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G016082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G016082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P07LogArgument = N3.frac (157632800048902494289283595748968801929) (96419018040485308103166681308625390625) := rfl
  have hInt10 : (96419018040485308103166681308625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (192838036080970616206333362617250781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (157632800048902494289283595748968801929 : Int) * 1 * (192838036080970616206333362617250781250 : Int) = (157632800048902494289283595748968801929 : Int) * 96419018040485308103166681308625390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P07LogArgument / pow2z q11EdgeS002G016082P07LogK) = N3.frac (157632800048902494289283595748968801929) (192838036080970616206333362617250781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (192838036080970616206333362617250781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (898780656010 : Int) * 192838036080970616206333362617250781250 ≤ (157632800048902494289283595748968801929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 122693986854513424961173567835310967404 rfl
  have hInt18 : (157632800048902494289283595748968801929 : Int) * 1099511627776 < ((898780656010 : Int)+1) * 192838036080970616206333362617250781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70144049226457191245159794781939813845 rfl
  have hBridge19 : (rdn (q11EdgeS002G016082P07LogArgument / pow2z q11EdgeS002G016082P07LogK)) = N3.frac (898780656010) 1099511627776 := root129_rdn_cert (898780656010 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G016082P07LogDown = N3.frac (449390328005) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (898780656010 : Int) * 549755813888 = (449390328005 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G016082P07LogArgument / pow2z q11EdgeS002G016082P07LogK)) = q11EdgeS002G016082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G016082P07LogUp_exact : rup (q11EdgeS002G016082P07LogArgument / pow2z q11EdgeS002G016082P07LogK) = q11EdgeS002G016082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G016082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G016082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G016082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P07LogArgument = N3.frac (157632800048902494289283595748968801929) (96419018040485308103166681308625390625) := rfl
  have hInt10 : (96419018040485308103166681308625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (192838036080970616206333362617250781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (157632800048902494289283595748968801929 : Int) * 1 * (192838036080970616206333362617250781250 : Int) = (157632800048902494289283595748968801929 : Int) * 96419018040485308103166681308625390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P07LogArgument / pow2z q11EdgeS002G016082P07LogK) = N3.frac (157632800048902494289283595748968801929) (192838036080970616206333362617250781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (192838036080970616206333362617250781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((898780656011 : Int)-1) * 192838036080970616206333362617250781250 < (157632800048902494289283595748968801929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122693986854513424961173567835310967403 rfl
  have hInt18 : (157632800048902494289283595748968801929 : Int) * 1099511627776 ≤ (898780656011 : Int) * 192838036080970616206333362617250781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70144049226457191245159794781939813846 rfl
  have hBridge19 : (rup (q11EdgeS002G016082P07LogArgument / pow2z q11EdgeS002G016082P07LogK)) = N3.frac (898780656011) 1099511627776 := root129_rup_cert (898780656011 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G016082P07LogUp = N3.frac (898780656011) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (898780656011 : Int) * 1099511627776 = (898780656011 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G016082P07LogArgument / pow2z q11EdgeS002G016082P07LogK)) = q11EdgeS002G016082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G016082P07LogY_exact : logCoordinate q11EdgeS002G016082P07LogDown = q11EdgeS002G016082P07LogY := by
  have hBridge1 : q11EdgeS002G016082P07LogDown = N3.frac (449390328005) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((449390328005 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-100365485883 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G016082P07LogDown - (1 : Rat)) = N3.frac (-100365485883) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((449390328005 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (999146141893 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G016082P07LogDown + (1 : Rat)) = N3.frac (999146141893) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (999146141893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (999146141893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-100365485883 : Int) * 549755813888 * (999146141893 : Int) = (-100365485883 : Int) * 549755813888 * (999146141893 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G016082P07LogDown - (1 : Rat)) / (q11EdgeS002G016082P07LogDown + (1 : Rat))) = N3.frac (-100365485883) (999146141893) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G016082P07LogDown = ((q11EdgeS002G016082P07LogDown - (1 : Rat)) / (q11EdgeS002G016082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G016082P07LogDown = N3.frac (-100365485883) (999146141893) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G016082P07LogY = N3.frac (-100365485883) (999146141893) := rfl
  have hInt23 : (999146141893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (999146141893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-100365485883 : Int) * 999146141893 = (-100365485883 : Int) * 999146141893 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G016082P07LogDown = q11EdgeS002G016082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G016082P07LogH0 : Rat := ((383017005638475250057232684596399853552781487428026480519002335213809711150726039978750236329522545526047741209361088523948 : Rat) / 381725248771584247349696283290791247349702323407426776925756399848543659188476756780804157229477168763939453006045888015865)
def q11EdgeS002G016082P07LogH1 : Rat := ((384709801089446351168178051311790598558728183951020636285793152747655010415787737746473409333223041 : Rat) / 1147133889111706733668669086733297678425123253136469415650298449154337341130895835229047006735237155)
def q11EdgeS002G016082P07LogH2 : Rat := ((77162865571504855900020513705136496761800023336587872048750127181250582368 : Rat) / 383031793382878881100697617737138369512993539232000913041470333212423321865)
def q11EdgeS002G016082P07LogH3 : Rat := ((11049223598263851704224934155049865834436318277191 : Rat) / 76737348343381190222970216403755605938073820481277)
def q11EdgeS002G016082P07LogH4 : Rat := ((11071882218265111836465140 : Rat) / 98831008273107022072721451)
def q11EdgeS002G016082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G016082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G016082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G016082P07LogP1 : Rat := ((10073230756530672289689 : Rat) / 998293012859666889623449)
def q11EdgeS002G016082P07LogP2 : Rat := ((101469977874315500395985966028811765935716721 : Rat) / 996588939524431041856756057191631245949010655601)
def q11EdgeS002G016082P07LogP3 : Rat := ((1022130501988041706529631187604519521535554903253761401918353189769 : Rat) / 994887775020464626235578227888671089644139062940262111796026839512787849)
def q11EdgeS002G016082P07LogP4 : Rat := ((10296156409814077196275967963215958373385150688480365492222477191409498419610911958991841 : Rat) / 993189514382430072440406135699824829805301517867073087143115540393365663316792930934239832671201)
def q11EdgeS002G016082P07LogP5 : Rat := ((103715559421389587552277439327270037939763654106883802492104706350691943963514888346082773064029388735539427449 : Rat) / 991494152653465577531678657898159084025200840019290329677289350255957556333705861768322486310330308477764813002716592249)
def q11EdgeS002G016082P07LogP6 : Rat := ((1044750763094326130984280208104850897406494282771507909166100010989290660678561388464271889425406123334522760754573193896896926273361 : Rat) / 989801684885170637923860898892167772876232056666770867832011629673189086290881656163919947612198826733902600819278234016496180297110000082046801)
theorem q11EdgeS002G016082P07LogH6_exact : hsum (q11EdgeS002G016082P07LogY ^ 2) 6 0 = q11EdgeS002G016082P07LogH6 := by
  have hBridge1 : q11EdgeS002G016082P07LogY = N3.frac (-100365485883) (999146141893) := rfl
  have hInt2 : (999146141893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (999146141893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (998293012859666889623449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100365485883 : Int) * (-100365485883 : Int) * (998293012859666889623449 : Int) = (10073230756530672289689 : Int) * 999146141893 * 999146141893 := rfl
  have hBridge6 : (q11EdgeS002G016082P07LogY * q11EdgeS002G016082P07LogY) = N3.frac (10073230756530672289689) (998293012859666889623449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P07LogY ^ 2) = (q11EdgeS002G016082P07LogY * q11EdgeS002G016082P07LogY) := pow_two q11EdgeS002G016082P07LogY
  have hBridge8 : (q11EdgeS002G016082P07LogY ^ 2) = N3.frac (10073230756530672289689) (998293012859666889623449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G016082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G016082P07LogH5_exact : hsum (q11EdgeS002G016082P07LogY ^ 2) 5 1 = q11EdgeS002G016082P07LogH5 := by
  have hBridge1 : q11EdgeS002G016082P07LogY = N3.frac (-100365485883) (999146141893) := rfl
  have hInt2 : (999146141893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (999146141893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (998293012859666889623449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100365485883 : Int) * (-100365485883 : Int) * (998293012859666889623449 : Int) = (10073230756530672289689 : Int) * 999146141893 * 999146141893 := rfl
  have hBridge6 : (q11EdgeS002G016082P07LogY * q11EdgeS002G016082P07LogY) = N3.frac (10073230756530672289689) (998293012859666889623449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P07LogY ^ 2) = (q11EdgeS002G016082P07LogY * q11EdgeS002G016082P07LogY) := pow_two q11EdgeS002G016082P07LogY
  have hBridge8 : (q11EdgeS002G016082P07LogY ^ 2) = N3.frac (10073230756530672289689) (998293012859666889623449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (998293012859666889623449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10073230756530672289689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 998293012859666889623449 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G016082P07LogY ^ 2) * q11EdgeS002G016082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G016082P07LogY ^ 2) * q11EdgeS002G016082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G016082P07LogY ^ 2) * q11EdgeS002G016082P07LogH6)) = q11EdgeS002G016082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082P07LogY ^ 2) 5 0 q11EdgeS002G016082P07LogH6 q11EdgeS002G016082P07LogH5 q11EdgeS002G016082P07LogH6_exact hBridge32
theorem q11EdgeS002G016082P07LogH4_exact : hsum (q11EdgeS002G016082P07LogY ^ 2) 4 2 = q11EdgeS002G016082P07LogH4 := by
  have hBridge1 : q11EdgeS002G016082P07LogY = N3.frac (-100365485883) (999146141893) := rfl
  have hInt2 : (999146141893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (999146141893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (998293012859666889623449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100365485883 : Int) * (-100365485883 : Int) * (998293012859666889623449 : Int) = (10073230756530672289689 : Int) * 999146141893 * 999146141893 := rfl
  have hBridge6 : (q11EdgeS002G016082P07LogY * q11EdgeS002G016082P07LogY) = N3.frac (10073230756530672289689) (998293012859666889623449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P07LogY ^ 2) = (q11EdgeS002G016082P07LogY * q11EdgeS002G016082P07LogY) := pow_two q11EdgeS002G016082P07LogY
  have hBridge8 : (q11EdgeS002G016082P07LogY ^ 2) = N3.frac (10073230756530672289689) (998293012859666889623449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P07LogH4 = N3.frac (11071882218265111836465140) (98831008273107022072721451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (998293012859666889623449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10981223141456335785857939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10073230756530672289689 : Int) * (1 : Int) * (10981223141456335785857939 : Int) = (10073230756530672289689 : Int) * 998293012859666889623449 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G016082P07LogY ^ 2) * q11EdgeS002G016082P07LogH5) = N3.frac (10073230756530672289689) (10981223141456335785857939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10981223141456335785857939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (98831008273107022072721451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10981223141456335785857939 + (10073230756530672289689 : Int) * 9) * (98831008273107022072721451 : Int) = (11071882218265111836465140 : Int) * 9 * 10981223141456335785857939 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G016082P07LogY ^ 2) * q11EdgeS002G016082P07LogH5)) = N3.frac (11071882218265111836465140) (98831008273107022072721451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (98831008273107022072721451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (98831008273107022072721451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11071882218265111836465140 : Int) * 98831008273107022072721451 = (11071882218265111836465140 : Int) * 98831008273107022072721451 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G016082P07LogY ^ 2) * q11EdgeS002G016082P07LogH5)) = q11EdgeS002G016082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082P07LogY ^ 2) 4 1 q11EdgeS002G016082P07LogH5 q11EdgeS002G016082P07LogH4 q11EdgeS002G016082P07LogH5_exact hBridge32
theorem q11EdgeS002G016082P07LogH3_exact : hsum (q11EdgeS002G016082P07LogY ^ 2) 3 3 = q11EdgeS002G016082P07LogH3 := by
  have hBridge1 : q11EdgeS002G016082P07LogY = N3.frac (-100365485883) (999146141893) := rfl
  have hInt2 : (999146141893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (999146141893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (998293012859666889623449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100365485883 : Int) * (-100365485883 : Int) * (998293012859666889623449 : Int) = (10073230756530672289689 : Int) * 999146141893 * 999146141893 := rfl
  have hBridge6 : (q11EdgeS002G016082P07LogY * q11EdgeS002G016082P07LogY) = N3.frac (10073230756530672289689) (998293012859666889623449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P07LogY ^ 2) = (q11EdgeS002G016082P07LogY * q11EdgeS002G016082P07LogY) := pow_two q11EdgeS002G016082P07LogY
  have hBridge8 : (q11EdgeS002G016082P07LogY ^ 2) = N3.frac (10073230756530672289689) (998293012859666889623449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P07LogH3 = N3.frac (11049223598263851704224934155049865834436318277191) (76737348343381190222970216403755605938073820481277) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082P07LogH4 = N3.frac (11071882218265111836465140) (98831008273107022072721451) := rfl
  have hInt19 : (998293012859666889623449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (98831008273107022072721451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10962478334768741460424316629107943705439117211611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10073230756530672289689 : Int) * (11071882218265111836465140 : Int) * (10962478334768741460424316629107943705439117211611 : Int) = (12392180499301463400088217991703161285314437940 : Int) * 998293012859666889623449 * 98831008273107022072721451 := rfl
  have hBridge23 : ((q11EdgeS002G016082P07LogY ^ 2) * q11EdgeS002G016082P07LogH4) = N3.frac (12392180499301463400088217991703161285314437940) (10962478334768741460424316629107943705439117211611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10962478334768741460424316629107943705439117211611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (76737348343381190222970216403755605938073820481277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10962478334768741460424316629107943705439117211611 + (12392180499301463400088217991703161285314437940 : Int) * 7) * (76737348343381190222970216403755605938073820481277 : Int) = (11049223598263851704224934155049865834436318277191 : Int) * 7 * 10962478334768741460424316629107943705439117211611 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G016082P07LogY ^ 2) * q11EdgeS002G016082P07LogH4)) = N3.frac (11049223598263851704224934155049865834436318277191) (76737348343381190222970216403755605938073820481277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (76737348343381190222970216403755605938073820481277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (76737348343381190222970216403755605938073820481277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11049223598263851704224934155049865834436318277191 : Int) * 76737348343381190222970216403755605938073820481277 = (11049223598263851704224934155049865834436318277191 : Int) * 76737348343381190222970216403755605938073820481277 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G016082P07LogY ^ 2) * q11EdgeS002G016082P07LogH4)) = q11EdgeS002G016082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082P07LogY ^ 2) 3 2 q11EdgeS002G016082P07LogH4 q11EdgeS002G016082P07LogH3 q11EdgeS002G016082P07LogH4_exact hBridge32
theorem q11EdgeS002G016082P07LogH2_exact : hsum (q11EdgeS002G016082P07LogY ^ 2) 2 4 = q11EdgeS002G016082P07LogH2 := by
  have hBridge1 : q11EdgeS002G016082P07LogY = N3.frac (-100365485883) (999146141893) := rfl
  have hInt2 : (999146141893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (999146141893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (998293012859666889623449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100365485883 : Int) * (-100365485883 : Int) * (998293012859666889623449 : Int) = (10073230756530672289689 : Int) * 999146141893 * 999146141893 := rfl
  have hBridge6 : (q11EdgeS002G016082P07LogY * q11EdgeS002G016082P07LogY) = N3.frac (10073230756530672289689) (998293012859666889623449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P07LogY ^ 2) = (q11EdgeS002G016082P07LogY * q11EdgeS002G016082P07LogY) := pow_two q11EdgeS002G016082P07LogY
  have hBridge8 : (q11EdgeS002G016082P07LogY ^ 2) = N3.frac (10073230756530672289689) (998293012859666889623449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P07LogH2 = N3.frac (77162865571504855900020513705136496761800023336587872048750127181250582368) (383031793382878881100697617737138369512993539232000913041470333212423321865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082P07LogH3 = N3.frac (11049223598263851704224934155049865834436318277191) (76737348343381190222970216403755605938073820481277) := rfl
  have hInt19 : (998293012859666889623449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (76737348343381190222970216403755605938073820481277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (76606358676575776220139523547427673902598707846400182608294066642484664373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10073230756530672289689 : Int) * (11049223598263851704224934155049865834436318277191 : Int) * (76606358676575776220139523547427673902598707846400182608294066642484664373 : Int) = (111301378985815935976198031541764571840263098037537888091212107753183599 : Int) * 998293012859666889623449 * 76737348343381190222970216403755605938073820481277 := rfl
  have hBridge23 : ((q11EdgeS002G016082P07LogY ^ 2) * q11EdgeS002G016082P07LogH3) = N3.frac (111301378985815935976198031541764571840263098037537888091212107753183599) (76606358676575776220139523547427673902598707846400182608294066642484664373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (76606358676575776220139523547427673902598707846400182608294066642484664373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (383031793382878881100697617737138369512993539232000913041470333212423321865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 76606358676575776220139523547427673902598707846400182608294066642484664373 + (111301378985815935976198031541764571840263098037537888091212107753183599 : Int) * 5) * (383031793382878881100697617737138369512993539232000913041470333212423321865 : Int) = (77162865571504855900020513705136496761800023336587872048750127181250582368 : Int) * 5 * 76606358676575776220139523547427673902598707846400182608294066642484664373 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G016082P07LogY ^ 2) * q11EdgeS002G016082P07LogH3)) = N3.frac (77162865571504855900020513705136496761800023336587872048750127181250582368) (383031793382878881100697617737138369512993539232000913041470333212423321865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (383031793382878881100697617737138369512993539232000913041470333212423321865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (383031793382878881100697617737138369512993539232000913041470333212423321865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (77162865571504855900020513705136496761800023336587872048750127181250582368 : Int) * 383031793382878881100697617737138369512993539232000913041470333212423321865 = (77162865571504855900020513705136496761800023336587872048750127181250582368 : Int) * 383031793382878881100697617737138369512993539232000913041470333212423321865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G016082P07LogY ^ 2) * q11EdgeS002G016082P07LogH3)) = q11EdgeS002G016082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082P07LogY ^ 2) 2 3 q11EdgeS002G016082P07LogH3 q11EdgeS002G016082P07LogH2 q11EdgeS002G016082P07LogH3_exact hBridge32
theorem q11EdgeS002G016082P07LogH1_exact : hsum (q11EdgeS002G016082P07LogY ^ 2) 1 5 = q11EdgeS002G016082P07LogH1 := by
  have hBridge1 : q11EdgeS002G016082P07LogY = N3.frac (-100365485883) (999146141893) := rfl
  have hInt2 : (999146141893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (999146141893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (998293012859666889623449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100365485883 : Int) * (-100365485883 : Int) * (998293012859666889623449 : Int) = (10073230756530672289689 : Int) * 999146141893 * 999146141893 := rfl
  have hBridge6 : (q11EdgeS002G016082P07LogY * q11EdgeS002G016082P07LogY) = N3.frac (10073230756530672289689) (998293012859666889623449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P07LogY ^ 2) = (q11EdgeS002G016082P07LogY * q11EdgeS002G016082P07LogY) := pow_two q11EdgeS002G016082P07LogY
  have hBridge8 : (q11EdgeS002G016082P07LogY ^ 2) = N3.frac (10073230756530672289689) (998293012859666889623449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P07LogH1 = N3.frac (384709801089446351168178051311790598558728183951020636285793152747655010415787737746473409333223041) (1147133889111706733668669086733297678425123253136469415650298449154337341130895835229047006735237155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082P07LogH2 = N3.frac (77162865571504855900020513705136496761800023336587872048750127181250582368) (383031793382878881100697617737138369512993539232000913041470333212423321865) := rfl
  have hInt19 : (998293012859666889623449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (383031793382878881100697617737138369512993539232000913041470333212423321865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (382377963037235577889556362244432559475041084378823138550099483051445780376965278409682335578412385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10073230756530672289689 : Int) * (77162865571504855900020513705136496761800023336587872048750127181250582368 : Int) * (382377963037235577889556362244432559475041084378823138550099483051445780376965278409682335578412385 : Int) = (777279350736924426207229689119346361229033190732499245231223232069743346274153112263691251603552 : Int) * 998293012859666889623449 * 383031793382878881100697617737138369512993539232000913041470333212423321865 := rfl
  have hBridge23 : ((q11EdgeS002G016082P07LogY ^ 2) * q11EdgeS002G016082P07LogH2) = N3.frac (777279350736924426207229689119346361229033190732499245231223232069743346274153112263691251603552) (382377963037235577889556362244432559475041084378823138550099483051445780376965278409682335578412385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (382377963037235577889556362244432559475041084378823138550099483051445780376965278409682335578412385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1147133889111706733668669086733297678425123253136469415650298449154337341130895835229047006735237155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 382377963037235577889556362244432559475041084378823138550099483051445780376965278409682335578412385 + (777279350736924426207229689119346361229033190732499245231223232069743346274153112263691251603552 : Int) * 3) * (1147133889111706733668669086733297678425123253136469415650298449154337341130895835229047006735237155 : Int) = (384709801089446351168178051311790598558728183951020636285793152747655010415787737746473409333223041 : Int) * 3 * 382377963037235577889556362244432559475041084378823138550099483051445780376965278409682335578412385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G016082P07LogY ^ 2) * q11EdgeS002G016082P07LogH2)) = N3.frac (384709801089446351168178051311790598558728183951020636285793152747655010415787737746473409333223041) (1147133889111706733668669086733297678425123253136469415650298449154337341130895835229047006735237155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1147133889111706733668669086733297678425123253136469415650298449154337341130895835229047006735237155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1147133889111706733668669086733297678425123253136469415650298449154337341130895835229047006735237155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (384709801089446351168178051311790598558728183951020636285793152747655010415787737746473409333223041 : Int) * 1147133889111706733668669086733297678425123253136469415650298449154337341130895835229047006735237155 = (384709801089446351168178051311790598558728183951020636285793152747655010415787737746473409333223041 : Int) * 1147133889111706733668669086733297678425123253136469415650298449154337341130895835229047006735237155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G016082P07LogY ^ 2) * q11EdgeS002G016082P07LogH2)) = q11EdgeS002G016082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082P07LogY ^ 2) 1 4 q11EdgeS002G016082P07LogH2 q11EdgeS002G016082P07LogH1 q11EdgeS002G016082P07LogH2_exact hBridge32
theorem q11EdgeS002G016082P07LogH0_exact : hsum (q11EdgeS002G016082P07LogY ^ 2) 0 6 = q11EdgeS002G016082P07LogH0 := by
  have hBridge1 : q11EdgeS002G016082P07LogY = N3.frac (-100365485883) (999146141893) := rfl
  have hInt2 : (999146141893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (999146141893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (998293012859666889623449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100365485883 : Int) * (-100365485883 : Int) * (998293012859666889623449 : Int) = (10073230756530672289689 : Int) * 999146141893 * 999146141893 := rfl
  have hBridge6 : (q11EdgeS002G016082P07LogY * q11EdgeS002G016082P07LogY) = N3.frac (10073230756530672289689) (998293012859666889623449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P07LogY ^ 2) = (q11EdgeS002G016082P07LogY * q11EdgeS002G016082P07LogY) := pow_two q11EdgeS002G016082P07LogY
  have hBridge8 : (q11EdgeS002G016082P07LogY ^ 2) = N3.frac (10073230756530672289689) (998293012859666889623449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P07LogH0 = N3.frac (383017005638475250057232684596399853552781487428026480519002335213809711150726039978750236329522545526047741209361088523948) (381725248771584247349696283290791247349702323407426776925756399848543659188476756780804157229477168763939453006045888015865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082P07LogH1 = N3.frac (384709801089446351168178051311790598558728183951020636285793152747655010415787737746473409333223041) (1147133889111706733668669086733297678425123253136469415650298449154337341130895835229047006735237155) := rfl
  have hInt19 : (998293012859666889623449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1147133889111706733668669086733297678425123253136469415650298449154337341130895835229047006735237155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (381725248771584247349696283290791247349702323407426776925756399848543659188476756780804157229477168763939453006045888015865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10073230756530672289689 : Int) * (384709801089446351168178051311790598558728183951020636285793152747655010415787737746473409333223041 : Int) * (381725248771584247349696283290791247349702323407426776925756399848543659188476756780804157229477168763939453006045888015865 : Int) = (1291756866891002707536401305608606203079164020599703593245935365266051962249283197946079100045376762108288203315200508083 : Int) * 998293012859666889623449 * 1147133889111706733668669086733297678425123253136469415650298449154337341130895835229047006735237155 := rfl
  have hBridge23 : ((q11EdgeS002G016082P07LogY ^ 2) * q11EdgeS002G016082P07LogH1) = N3.frac (1291756866891002707536401305608606203079164020599703593245935365266051962249283197946079100045376762108288203315200508083) (381725248771584247349696283290791247349702323407426776925756399848543659188476756780804157229477168763939453006045888015865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (381725248771584247349696283290791247349702323407426776925756399848543659188476756780804157229477168763939453006045888015865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (381725248771584247349696283290791247349702323407426776925756399848543659188476756780804157229477168763939453006045888015865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 381725248771584247349696283290791247349702323407426776925756399848543659188476756780804157229477168763939453006045888015865 + (1291756866891002707536401305608606203079164020599703593245935365266051962249283197946079100045376762108288203315200508083 : Int) * 1) * (381725248771584247349696283290791247349702323407426776925756399848543659188476756780804157229477168763939453006045888015865 : Int) = (383017005638475250057232684596399853552781487428026480519002335213809711150726039978750236329522545526047741209361088523948 : Int) * 1 * 381725248771584247349696283290791247349702323407426776925756399848543659188476756780804157229477168763939453006045888015865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G016082P07LogY ^ 2) * q11EdgeS002G016082P07LogH1)) = N3.frac (383017005638475250057232684596399853552781487428026480519002335213809711150726039978750236329522545526047741209361088523948) (381725248771584247349696283290791247349702323407426776925756399848543659188476756780804157229477168763939453006045888015865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (381725248771584247349696283290791247349702323407426776925756399848543659188476756780804157229477168763939453006045888015865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (381725248771584247349696283290791247349702323407426776925756399848543659188476756780804157229477168763939453006045888015865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (383017005638475250057232684596399853552781487428026480519002335213809711150726039978750236329522545526047741209361088523948 : Int) * 381725248771584247349696283290791247349702323407426776925756399848543659188476756780804157229477168763939453006045888015865 = (383017005638475250057232684596399853552781487428026480519002335213809711150726039978750236329522545526047741209361088523948 : Int) * 381725248771584247349696283290791247349702323407426776925756399848543659188476756780804157229477168763939453006045888015865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G016082P07LogY ^ 2) * q11EdgeS002G016082P07LogH1)) = q11EdgeS002G016082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082P07LogY ^ 2) 0 5 q11EdgeS002G016082P07LogH1 q11EdgeS002G016082P07LogH0 q11EdgeS002G016082P07LogH1_exact hBridge32
theorem q11EdgeS002G016082P07LogP0_exact : (q11EdgeS002G016082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G016082P07LogP0 := by
  have hBridge1 : q11EdgeS002G016082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G016082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G016082P07LogP1_exact : (q11EdgeS002G016082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G016082P07LogP1 := by
  have hBridge1 : q11EdgeS002G016082P07LogP1 = N3.frac (10073230756530672289689) (998293012859666889623449) := rfl
  have hBridge2 : q11EdgeS002G016082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G016082P07LogY = N3.frac (-100365485883) (999146141893) := rfl
  have hInt4 : (999146141893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (999146141893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (998293012859666889623449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100365485883 : Int) * (-100365485883 : Int) * (998293012859666889623449 : Int) = (10073230756530672289689 : Int) * 999146141893 * 999146141893 := rfl
  have hBridge8 : (q11EdgeS002G016082P07LogY * q11EdgeS002G016082P07LogY) = N3.frac (10073230756530672289689) (998293012859666889623449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P07LogY ^ 2) = (q11EdgeS002G016082P07LogY * q11EdgeS002G016082P07LogY) := pow_two q11EdgeS002G016082P07LogY
  have hBridge10 : (q11EdgeS002G016082P07LogY ^ 2) = N3.frac (10073230756530672289689) (998293012859666889623449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (998293012859666889623449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (998293012859666889623449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10073230756530672289689 : Int) * (998293012859666889623449 : Int) = (10073230756530672289689 : Int) * 1 * 998293012859666889623449 := rfl
  have hBridge15 : (q11EdgeS002G016082P07LogP0 * (q11EdgeS002G016082P07LogY ^ 2)) = N3.frac (10073230756530672289689) (998293012859666889623449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (998293012859666889623449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (998293012859666889623449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10073230756530672289689 : Int) * 998293012859666889623449 = (10073230756530672289689 : Int) * 998293012859666889623449 := rfl
  have hBridge19 : (q11EdgeS002G016082P07LogP0 * (q11EdgeS002G016082P07LogY ^ 2)) = q11EdgeS002G016082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P07LogY ^ 2) 0 q11EdgeS002G016082P07LogP0 q11EdgeS002G016082P07LogP1 q11EdgeS002G016082P07LogP0_exact hBridge19
theorem q11EdgeS002G016082P07LogP2_exact : (q11EdgeS002G016082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G016082P07LogP2 := by
  have hBridge1 : q11EdgeS002G016082P07LogP2 = N3.frac (101469977874315500395985966028811765935716721) (996588939524431041856756057191631245949010655601) := rfl
  have hBridge2 : q11EdgeS002G016082P07LogP1 = N3.frac (10073230756530672289689) (998293012859666889623449) := rfl
  have hBridge3 : q11EdgeS002G016082P07LogY = N3.frac (-100365485883) (999146141893) := rfl
  have hInt4 : (999146141893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (999146141893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (998293012859666889623449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100365485883 : Int) * (-100365485883 : Int) * (998293012859666889623449 : Int) = (10073230756530672289689 : Int) * 999146141893 * 999146141893 := rfl
  have hBridge8 : (q11EdgeS002G016082P07LogY * q11EdgeS002G016082P07LogY) = N3.frac (10073230756530672289689) (998293012859666889623449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P07LogY ^ 2) = (q11EdgeS002G016082P07LogY * q11EdgeS002G016082P07LogY) := pow_two q11EdgeS002G016082P07LogY
  have hBridge10 : (q11EdgeS002G016082P07LogY ^ 2) = N3.frac (10073230756530672289689) (998293012859666889623449) := hBridge9.trans hBridge8
  have hInt11 : (998293012859666889623449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (998293012859666889623449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (996588939524431041856756057191631245949010655601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10073230756530672289689 : Int) * (10073230756530672289689 : Int) * (996588939524431041856756057191631245949010655601 : Int) = (101469977874315500395985966028811765935716721 : Int) * 998293012859666889623449 * 998293012859666889623449 := rfl
  have hBridge15 : (q11EdgeS002G016082P07LogP1 * (q11EdgeS002G016082P07LogY ^ 2)) = N3.frac (101469977874315500395985966028811765935716721) (996588939524431041856756057191631245949010655601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (996588939524431041856756057191631245949010655601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (996588939524431041856756057191631245949010655601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (101469977874315500395985966028811765935716721 : Int) * 996588939524431041856756057191631245949010655601 = (101469977874315500395985966028811765935716721 : Int) * 996588939524431041856756057191631245949010655601 := rfl
  have hBridge19 : (q11EdgeS002G016082P07LogP1 * (q11EdgeS002G016082P07LogY ^ 2)) = q11EdgeS002G016082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P07LogY ^ 2) 1 q11EdgeS002G016082P07LogP1 q11EdgeS002G016082P07LogP2 q11EdgeS002G016082P07LogP1_exact hBridge19
theorem q11EdgeS002G016082P07LogP3_exact : (q11EdgeS002G016082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G016082P07LogP3 := by
  have hBridge1 : q11EdgeS002G016082P07LogP3 = N3.frac (1022130501988041706529631187604519521535554903253761401918353189769) (994887775020464626235578227888671089644139062940262111796026839512787849) := rfl
  have hBridge2 : q11EdgeS002G016082P07LogP2 = N3.frac (101469977874315500395985966028811765935716721) (996588939524431041856756057191631245949010655601) := rfl
  have hBridge3 : q11EdgeS002G016082P07LogY = N3.frac (-100365485883) (999146141893) := rfl
  have hInt4 : (999146141893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (999146141893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (998293012859666889623449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100365485883 : Int) * (-100365485883 : Int) * (998293012859666889623449 : Int) = (10073230756530672289689 : Int) * 999146141893 * 999146141893 := rfl
  have hBridge8 : (q11EdgeS002G016082P07LogY * q11EdgeS002G016082P07LogY) = N3.frac (10073230756530672289689) (998293012859666889623449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P07LogY ^ 2) = (q11EdgeS002G016082P07LogY * q11EdgeS002G016082P07LogY) := pow_two q11EdgeS002G016082P07LogY
  have hBridge10 : (q11EdgeS002G016082P07LogY ^ 2) = N3.frac (10073230756530672289689) (998293012859666889623449) := hBridge9.trans hBridge8
  have hInt11 : (996588939524431041856756057191631245949010655601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (998293012859666889623449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (994887775020464626235578227888671089644139062940262111796026839512787849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (101469977874315500395985966028811765935716721 : Int) * (10073230756530672289689 : Int) * (994887775020464626235578227888671089644139062940262111796026839512787849 : Int) = (1022130501988041706529631187604519521535554903253761401918353189769 : Int) * 996588939524431041856756057191631245949010655601 * 998293012859666889623449 := rfl
  have hBridge15 : (q11EdgeS002G016082P07LogP2 * (q11EdgeS002G016082P07LogY ^ 2)) = N3.frac (1022130501988041706529631187604519521535554903253761401918353189769) (994887775020464626235578227888671089644139062940262111796026839512787849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (994887775020464626235578227888671089644139062940262111796026839512787849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (994887775020464626235578227888671089644139062940262111796026839512787849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1022130501988041706529631187604519521535554903253761401918353189769 : Int) * 994887775020464626235578227888671089644139062940262111796026839512787849 = (1022130501988041706529631187604519521535554903253761401918353189769 : Int) * 994887775020464626235578227888671089644139062940262111796026839512787849 := rfl
  have hBridge19 : (q11EdgeS002G016082P07LogP2 * (q11EdgeS002G016082P07LogY ^ 2)) = q11EdgeS002G016082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P07LogY ^ 2) 2 q11EdgeS002G016082P07LogP2 q11EdgeS002G016082P07LogP3 q11EdgeS002G016082P07LogP2_exact hBridge19
theorem q11EdgeS002G016082P07LogP4_exact : (q11EdgeS002G016082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G016082P07LogP4 := by
  have hBridge1 : q11EdgeS002G016082P07LogP4 = N3.frac (10296156409814077196275967963215958373385150688480365492222477191409498419610911958991841) (993189514382430072440406135699824829805301517867073087143115540393365663316792930934239832671201) := rfl
  have hBridge2 : q11EdgeS002G016082P07LogP3 = N3.frac (1022130501988041706529631187604519521535554903253761401918353189769) (994887775020464626235578227888671089644139062940262111796026839512787849) := rfl
  have hBridge3 : q11EdgeS002G016082P07LogY = N3.frac (-100365485883) (999146141893) := rfl
  have hInt4 : (999146141893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (999146141893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (998293012859666889623449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100365485883 : Int) * (-100365485883 : Int) * (998293012859666889623449 : Int) = (10073230756530672289689 : Int) * 999146141893 * 999146141893 := rfl
  have hBridge8 : (q11EdgeS002G016082P07LogY * q11EdgeS002G016082P07LogY) = N3.frac (10073230756530672289689) (998293012859666889623449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P07LogY ^ 2) = (q11EdgeS002G016082P07LogY * q11EdgeS002G016082P07LogY) := pow_two q11EdgeS002G016082P07LogY
  have hBridge10 : (q11EdgeS002G016082P07LogY ^ 2) = N3.frac (10073230756530672289689) (998293012859666889623449) := hBridge9.trans hBridge8
  have hInt11 : (994887775020464626235578227888671089644139062940262111796026839512787849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (998293012859666889623449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (993189514382430072440406135699824829805301517867073087143115540393365663316792930934239832671201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1022130501988041706529631187604519521535554903253761401918353189769 : Int) * (10073230756530672289689 : Int) * (993189514382430072440406135699824829805301517867073087143115540393365663316792930934239832671201 : Int) = (10296156409814077196275967963215958373385150688480365492222477191409498419610911958991841 : Int) * 994887775020464626235578227888671089644139062940262111796026839512787849 * 998293012859666889623449 := rfl
  have hBridge15 : (q11EdgeS002G016082P07LogP3 * (q11EdgeS002G016082P07LogY ^ 2)) = N3.frac (10296156409814077196275967963215958373385150688480365492222477191409498419610911958991841) (993189514382430072440406135699824829805301517867073087143115540393365663316792930934239832671201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (993189514382430072440406135699824829805301517867073087143115540393365663316792930934239832671201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (993189514382430072440406135699824829805301517867073087143115540393365663316792930934239832671201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10296156409814077196275967963215958373385150688480365492222477191409498419610911958991841 : Int) * 993189514382430072440406135699824829805301517867073087143115540393365663316792930934239832671201 = (10296156409814077196275967963215958373385150688480365492222477191409498419610911958991841 : Int) * 993189514382430072440406135699824829805301517867073087143115540393365663316792930934239832671201 := rfl
  have hBridge19 : (q11EdgeS002G016082P07LogP3 * (q11EdgeS002G016082P07LogY ^ 2)) = q11EdgeS002G016082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P07LogY ^ 2) 3 q11EdgeS002G016082P07LogP3 q11EdgeS002G016082P07LogP4 q11EdgeS002G016082P07LogP3_exact hBridge19
theorem q11EdgeS002G016082P07LogP5_exact : (q11EdgeS002G016082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G016082P07LogP5 := by
  have hBridge1 : q11EdgeS002G016082P07LogP5 = N3.frac (103715559421389587552277439327270037939763654106883802492104706350691943963514888346082773064029388735539427449) (991494152653465577531678657898159084025200840019290329677289350255957556333705861768322486310330308477764813002716592249) := rfl
  have hBridge2 : q11EdgeS002G016082P07LogP4 = N3.frac (10296156409814077196275967963215958373385150688480365492222477191409498419610911958991841) (993189514382430072440406135699824829805301517867073087143115540393365663316792930934239832671201) := rfl
  have hBridge3 : q11EdgeS002G016082P07LogY = N3.frac (-100365485883) (999146141893) := rfl
  have hInt4 : (999146141893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (999146141893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (998293012859666889623449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100365485883 : Int) * (-100365485883 : Int) * (998293012859666889623449 : Int) = (10073230756530672289689 : Int) * 999146141893 * 999146141893 := rfl
  have hBridge8 : (q11EdgeS002G016082P07LogY * q11EdgeS002G016082P07LogY) = N3.frac (10073230756530672289689) (998293012859666889623449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P07LogY ^ 2) = (q11EdgeS002G016082P07LogY * q11EdgeS002G016082P07LogY) := pow_two q11EdgeS002G016082P07LogY
  have hBridge10 : (q11EdgeS002G016082P07LogY ^ 2) = N3.frac (10073230756530672289689) (998293012859666889623449) := hBridge9.trans hBridge8
  have hInt11 : (993189514382430072440406135699824829805301517867073087143115540393365663316792930934239832671201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (998293012859666889623449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (991494152653465577531678657898159084025200840019290329677289350255957556333705861768322486310330308477764813002716592249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10296156409814077196275967963215958373385150688480365492222477191409498419610911958991841 : Int) * (10073230756530672289689 : Int) * (991494152653465577531678657898159084025200840019290329677289350255957556333705861768322486310330308477764813002716592249 : Int) = (103715559421389587552277439327270037939763654106883802492104706350691943963514888346082773064029388735539427449 : Int) * 993189514382430072440406135699824829805301517867073087143115540393365663316792930934239832671201 * 998293012859666889623449 := rfl
  have hBridge15 : (q11EdgeS002G016082P07LogP4 * (q11EdgeS002G016082P07LogY ^ 2)) = N3.frac (103715559421389587552277439327270037939763654106883802492104706350691943963514888346082773064029388735539427449) (991494152653465577531678657898159084025200840019290329677289350255957556333705861768322486310330308477764813002716592249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (991494152653465577531678657898159084025200840019290329677289350255957556333705861768322486310330308477764813002716592249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (991494152653465577531678657898159084025200840019290329677289350255957556333705861768322486310330308477764813002716592249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (103715559421389587552277439327270037939763654106883802492104706350691943963514888346082773064029388735539427449 : Int) * 991494152653465577531678657898159084025200840019290329677289350255957556333705861768322486310330308477764813002716592249 = (103715559421389587552277439327270037939763654106883802492104706350691943963514888346082773064029388735539427449 : Int) * 991494152653465577531678657898159084025200840019290329677289350255957556333705861768322486310330308477764813002716592249 := rfl
  have hBridge19 : (q11EdgeS002G016082P07LogP4 * (q11EdgeS002G016082P07LogY ^ 2)) = q11EdgeS002G016082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P07LogY ^ 2) 4 q11EdgeS002G016082P07LogP4 q11EdgeS002G016082P07LogP5 q11EdgeS002G016082P07LogP4_exact hBridge19
theorem q11EdgeS002G016082P07LogP6_exact : (q11EdgeS002G016082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G016082P07LogP6 := by
  have hBridge1 : q11EdgeS002G016082P07LogP6 = N3.frac (1044750763094326130984280208104850897406494282771507909166100010989290660678561388464271889425406123334522760754573193896896926273361) (989801684885170637923860898892167772876232056666770867832011629673189086290881656163919947612198826733902600819278234016496180297110000082046801) := rfl
  have hBridge2 : q11EdgeS002G016082P07LogP5 = N3.frac (103715559421389587552277439327270037939763654106883802492104706350691943963514888346082773064029388735539427449) (991494152653465577531678657898159084025200840019290329677289350255957556333705861768322486310330308477764813002716592249) := rfl
  have hBridge3 : q11EdgeS002G016082P07LogY = N3.frac (-100365485883) (999146141893) := rfl
  have hInt4 : (999146141893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (999146141893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (998293012859666889623449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100365485883 : Int) * (-100365485883 : Int) * (998293012859666889623449 : Int) = (10073230756530672289689 : Int) * 999146141893 * 999146141893 := rfl
  have hBridge8 : (q11EdgeS002G016082P07LogY * q11EdgeS002G016082P07LogY) = N3.frac (10073230756530672289689) (998293012859666889623449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P07LogY ^ 2) = (q11EdgeS002G016082P07LogY * q11EdgeS002G016082P07LogY) := pow_two q11EdgeS002G016082P07LogY
  have hBridge10 : (q11EdgeS002G016082P07LogY ^ 2) = N3.frac (10073230756530672289689) (998293012859666889623449) := hBridge9.trans hBridge8
  have hInt11 : (991494152653465577531678657898159084025200840019290329677289350255957556333705861768322486310330308477764813002716592249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (998293012859666889623449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (989801684885170637923860898892167772876232056666770867832011629673189086290881656163919947612198826733902600819278234016496180297110000082046801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (103715559421389587552277439327270037939763654106883802492104706350691943963514888346082773064029388735539427449 : Int) * (10073230756530672289689 : Int) * (989801684885170637923860898892167772876232056666770867832011629673189086290881656163919947612198826733902600819278234016496180297110000082046801 : Int) = (1044750763094326130984280208104850897406494282771507909166100010989290660678561388464271889425406123334522760754573193896896926273361 : Int) * 991494152653465577531678657898159084025200840019290329677289350255957556333705861768322486310330308477764813002716592249 * 998293012859666889623449 := rfl
  have hBridge15 : (q11EdgeS002G016082P07LogP5 * (q11EdgeS002G016082P07LogY ^ 2)) = N3.frac (1044750763094326130984280208104850897406494282771507909166100010989290660678561388464271889425406123334522760754573193896896926273361) (989801684885170637923860898892167772876232056666770867832011629673189086290881656163919947612198826733902600819278234016496180297110000082046801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (989801684885170637923860898892167772876232056666770867832011629673189086290881656163919947612198826733902600819278234016496180297110000082046801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (989801684885170637923860898892167772876232056666770867832011629673189086290881656163919947612198826733902600819278234016496180297110000082046801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1044750763094326130984280208104850897406494282771507909166100010989290660678561388464271889425406123334522760754573193896896926273361 : Int) * 989801684885170637923860898892167772876232056666770867832011629673189086290881656163919947612198826733902600819278234016496180297110000082046801 = (1044750763094326130984280208104850897406494282771507909166100010989290660678561388464271889425406123334522760754573193896896926273361 : Int) * 989801684885170637923860898892167772876232056666770867832011629673189086290881656163919947612198826733902600819278234016496180297110000082046801 := rfl
  have hBridge19 : (q11EdgeS002G016082P07LogP5 * (q11EdgeS002G016082P07LogY ^ 2)) = q11EdgeS002G016082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P07LogY ^ 2) 5 q11EdgeS002G016082P07LogP5 q11EdgeS002G016082P07LogP6 q11EdgeS002G016082P07LogP5_exact hBridge19
def q11EdgeS002G016082P07LogPositive : QI := ⟨((540481227885 : Rat) / 1099511627776), ((33780076743 : Rat) / 68719476736)⟩
theorem q11EdgeS002G016082P07LogPositive_exact : logPos q11EdgeS002G016082P07LogArgument q11EdgeS002G016082P07LogK = q11EdgeS002G016082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G016082P07LogArgument q11EdgeS002G016082P07LogK q11EdgeS002G016082P07LogDown q11EdgeS002G016082P07LogUp q11EdgeS002G016082P07LogY q11EdgeS002G016082P07LogH0 q11EdgeS002G016082P07LogP6 q11EdgeS002G016082P07LogPositive
    q11EdgeS002G016082P07LogDown_exact q11EdgeS002G016082P07LogUp_exact q11EdgeS002G016082P07LogY_exact q11EdgeS002G016082P07LogH0_exact q11EdgeS002G016082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082P07LogDown = N3.frac (449390328005) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G016082P07LogUp = N3.frac (898780656011) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G016082P07LogY = N3.frac (-100365485883) (999146141893) := rfl
  have hBridge7 : q11EdgeS002G016082P07LogH0 = N3.frac (383017005638475250057232684596399853552781487428026480519002335213809711150726039978750236329522545526047741209361088523948) (381725248771584247349696283290791247349702323407426776925756399848543659188476756780804157229477168763939453006045888015865) := rfl
  have hBridge8 : q11EdgeS002G016082P07LogP6 = N3.frac (1044750763094326130984280208104850897406494282771507909166100010989290660678561388464271889425406123334522760754573193896896926273361) (989801684885170637923860898892167772876232056666770867832011629673189086290881656163919947612198826733902600819278234016496180297110000082046801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (449390328005 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 449390328004 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G016082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (999146141893 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 999146141892 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-100365485883 : Int) * 1 < (0 : Int) * 999146141893 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100365485882 rfl
  have hBridge16 : q11EdgeS002G016082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G016082P07LogY) = N3.frac (100365485883) (999146141893) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-100365485883) (999146141893))
  have hInt18 : (999146141893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (381725248771584247349696283290791247349702323407426776925756399848543659188476756780804157229477168763939453006045888015865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (381399309573274038348863251855315636604708137814548609708269462209425846612935230861045800377847477024018956134839530214368639525132445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-100365485883 : Int) * (383017005638475250057232684596399853552781487428026480519002335213809711150726039978750236329522545526047741209361088523948 : Int) * (381399309573274038348863251855315636604708137814548609708269462209425846612935230861045800377847477024018956134839530214368639525132445 : Int) = (-38441687872357319111264081947906161054374957771841333709080103388145652351146502050687750464313608779124769379132167677699816301426084 : Int) * 999146141893 * 381725248771584247349696283290791247349702323407426776925756399848543659188476756780804157229477168763939453006045888015865 := rfl
  have hBridge22 : (q11EdgeS002G016082P07LogY * q11EdgeS002G016082P07LogH0) = N3.frac (-38441687872357319111264081947906161054374957771841333709080103388145652351146502050687750464313608779124769379132167677699816301426084) (381399309573274038348863251855315636604708137814548609708269462209425846612935230861045800377847477024018956134839530214368639525132445) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (381399309573274038348863251855315636604708137814548609708269462209425846612935230861045800377847477024018956134839530214368639525132445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (381399309573274038348863251855315636604708137814548609708269462209425846612935230861045800377847477024018956134839530214368639525132445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-38441687872357319111264081947906161054374957771841333709080103388145652351146502050687750464313608779124769379132167677699816301426084 : Int) * (381399309573274038348863251855315636604708137814548609708269462209425846612935230861045800377847477024018956134839530214368639525132445 : Int) = (-76883375744714638222528163895812322108749915543682667418160206776291304702293004101375500928627217558249538758264335355399632602852168 : Int) * 1 * 381399309573274038348863251855315636604708137814548609708269462209425846612935230861045800377847477024018956134839530214368639525132445 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G016082P07LogY * q11EdgeS002G016082P07LogH0)) = N3.frac (-76883375744714638222528163895812322108749915543682667418160206776291304702293004101375500928627217558249538758264335355399632602852168) (381399309573274038348863251855315636604708137814548609708269462209425846612935230861045800377847477024018956134839530214368639525132445) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (999146141893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (989801684885170637923860898892167772876232056666770867832011629673189086290881656163919947612198826733902600819278234016496180297110000082046801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (988956534692209175610591248614908388104557551217572662129001841029074352029008264301626798044031135473599969751820308454492551861828779039805974673812734293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (100365485883 : Int) * (1044750763094326130984280208104850897406494282771507909166100010989290660678561388464271889425406123334522760754573193896896926273361 : Int) * (988956534692209175610591248614908388104557551217572662129001841029074352029008264301626798044031135473599969751820308454492551861828779039805974673812734293 : Int) = (104856917964597066696700784121463714927471383250023987172033056955111796668517896234659759367999335253072801031055302319749230211395105244462763 : Int) * 999146141893 * 989801684885170637923860898892167772876232056666770867832011629673189086290881656163919947612198826733902600819278234016496180297110000082046801 := rfl
  have hBridge32 : ((-q11EdgeS002G016082P07LogY) * q11EdgeS002G016082P07LogP6) = N3.frac (104856917964597066696700784121463714927471383250023987172033056955111796668517896234659759367999335253072801031055302319749230211395105244462763) (988956534692209175610591248614908388104557551217572662129001841029074352029008264301626798044031135473599969751820308454492551861828779039805974673812734293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (999146141893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (999146141893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (998293012859666889623449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-100365485883 : Int) * (-100365485883 : Int) * (998293012859666889623449 : Int) = (10073230756530672289689 : Int) * 999146141893 * 999146141893 := rfl
  have hBridge37 : (q11EdgeS002G016082P07LogY * q11EdgeS002G016082P07LogY) = N3.frac (10073230756530672289689) (998293012859666889623449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G016082P07LogY ^ 2) = (q11EdgeS002G016082P07LogY * q11EdgeS002G016082P07LogY) := pow_two q11EdgeS002G016082P07LogY
  have hBridge39 : (q11EdgeS002G016082P07LogY ^ 2) = N3.frac (10073230756530672289689) (998293012859666889623449) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (998293012859666889623449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (998293012859666889623449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 998293012859666889623449 - (10073230756530672289689 : Int) * 1) * (998293012859666889623449 : Int) = (988219782103136217333760 : Int) * 1 * 998293012859666889623449 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G016082P07LogY ^ 2)) = N3.frac (988219782103136217333760) (998293012859666889623449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (988956534692209175610591248614908388104557551217572662129001841029074352029008264301626798044031135473599969751820308454492551861828779039805974673812734293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (998293012859666889623449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (978977513248798611133684376309251270214773977050144550937152495550026437428927146728105783594740598807316954059222832096100384589855040123203906309529272320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (988219782103136217333760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (104856917964597066696700784121463714927471383250023987172033056955111796668517896234659759367999335253072801031055302319749230211395105244462763 : Int) * 998293012859666889623449 * (978977513248798611133684376309251270214773977050144550937152495550026437428927146728105783594740598807316954059222832096100384589855040123203906309529272320 : Int) = (104856917964597066696700784121463714927471383250023987172033056955111796668517896234659759367999335253072801031055302319749230211395105244462763 : Int) * 988956534692209175610591248614908388104557551217572662129001841029074352029008264301626798044031135473599969751820308454492551861828779039805974673812734293 * (988219782103136217333760 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G016082P07LogY) * q11EdgeS002G016082P07LogP6) / ((1 : Rat) - (q11EdgeS002G016082P07LogY ^ 2))) = N3.frac (104856917964597066696700784121463714927471383250023987172033056955111796668517896234659759367999335253072801031055302319749230211395105244462763) (978977513248798611133684376309251270214773977050144550937152495550026437428927146728105783594740598807316954059222832096100384589855040123203906309529272320) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (978977513248798611133684376309251270214773977050144550937152495550026437428927146728105783594740598807316954059222832096100384589855040123203906309529272320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (489488756624399305566842188154625635107386988525072275468576247775013218714463573364052891797370299403658477029611416048050192294927520061601953154764636160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (104856917964597066696700784121463714927471383250023987172033056955111796668517896234659759367999335253072801031055302319749230211395105244462763 : Int) * (489488756624399305566842188154625635107386988525072275468576247775013218714463573364052891797370299403658477029611416048050192294927520061601953154764636160 : Int) = (104856917964597066696700784121463714927471383250023987172033056955111796668517896234659759367999335253072801031055302319749230211395105244462763 : Int) * 1 * 978977513248798611133684376309251270214773977050144550937152495550026437428927146728105783594740598807316954059222832096100384589855040123203906309529272320 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G016082P07LogY) * q11EdgeS002G016082P07LogP6) / ((1 : Rat) - (q11EdgeS002G016082P07LogY ^ 2)))) = N3.frac (104856917964597066696700784121463714927471383250023987172033056955111796668517896234659759367999335253072801031055302319749230211395105244462763) (489488756624399305566842188154625635107386988525072275468576247775013218714463573364052891797370299403658477029611416048050192294927520061601953154764636160) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G016082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G016082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G016082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G016082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((898780656011 : Int) * 549755813888 - (449390328005 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G016082P07LogUp - q11EdgeS002G016082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (898780656010 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (449390328005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (898780656010 : Int) = (1 : Int) * 1099511627776 * (449390328005 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G016082P07LogUp - q11EdgeS002G016082P07LogDown) / q11EdgeS002G016082P07LogDown) = N3.frac (1) (898780656010) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (381399309573274038348863251855315636604708137814548609708269462209425846612935230861045800377847477024018956134839530214368639525132445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (489488756624399305566842188154625635107386988525072275468576247775013218714463573364052891797370299403658477029611416048050192294927520061601953154764636160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (37690634260078746528646848487906173903268798116430565211080371078676017841013695149032072668397513054081702731280079035699864806709419044743350392916876984320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-76883375744714638222528163895812322108749915543682667418160206776291304702293004101375500928627217558249538758264335355399632602852168 : Int) * 489488756624399305566842188154625635107386988525072275468576247775013218714463573364052891797370299403658477029611416048050192294927520061601953154764636160 - (104856917964597066696700784121463714927471383250023987172033056955111796668517896234659759367999335253072801031055302319749230211395105244462763 : Int) * 381399309573274038348863251855315636604708137814548609708269462209425846612935230861045800377847477024018956134839530214368639525132445) * (37690634260078746528646848487906173903268798116430565211080371078676017841013695149032072668397513054081702731280079035699864806709419044743350392916876984320 : Int) = (-7597767282587618781346841037468749992431721391773889955351660122950170925958060456726495973394814122052697639356985294184545712699044214451636762633463191919 : Int) * 381399309573274038348863251855315636604708137814548609708269462209425846612935230861045800377847477024018956134839530214368639525132445 * 489488756624399305566842188154625635107386988525072275468576247775013218714463573364052891797370299403658477029611416048050192294927520061601953154764636160 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G016082P07LogY * q11EdgeS002G016082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G016082P07LogY) * q11EdgeS002G016082P07LogP6) / ((1 : Rat) - (q11EdgeS002G016082P07LogY ^ 2))))) = N3.frac (-7597767282587618781346841037468749992431721391773889955351660122950170925958060456726495973394814122052697639356985294184545712699044214451636762633463191919) (37690634260078746528646848487906173903268798116430565211080371078676017841013695149032072668397513054081702731280079035699864806709419044743350392916876984320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G016082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (37690634260078746528646848487906173903268798116430565211080371078676017841013695149032072668397513054081702731280079035699864806709419044743350392916876984320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (3594458986289858487000164841452233686758880435603195687397038562648393425084466471579749361839057259948892853858955291337954025908414749597868956844032000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7597767282587618781346841037468749992431721391773889955351660122950170925958060456726495973394814122052697639356985294184545712699044214451636762633463191919 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 37690634260078746528646848487906173903268798116430565211080371078676017841013695149032072668397513054081702731280079035699864806709419044743350392916876984320) * (3594458986289858487000164841452233686758880435603195687397038562648393425084466471579749361839057259948892853858955291337954025908414749597868956844032000000000000000000000 : Int) = (1766909560041622621135929659231124189766996377310726716570017192106462790935010103024348332349707892299642217926900383973386074503518148821686261232937809685173170637739969 : Int) * 37690634260078746528646848487906173903268798116430565211080371078676017841013695149032072668397513054081702731280079035699864806709419044743350392916876984320 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G016082P07LogY * q11EdgeS002G016082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G016082P07LogY) * q11EdgeS002G016082P07LogP6) / ((1 : Rat) - (q11EdgeS002G016082P07LogY ^ 2))))) + ((q11EdgeS002G016082P07LogK : Rat) * L2.lo)) = N3.frac (1766909560041622621135929659231124189766996377310726716570017192106462790935010103024348332349707892299642217926900383973386074503518148821686261232937809685173170637739969) (3594458986289858487000164841452233686758880435603195687397038562648393425084466471579749361839057259948892853858955291337954025908414749597868956844032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (381399309573274038348863251855315636604708137814548609708269462209425846612935230861045800377847477024018956134839530214368639525132445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (489488756624399305566842188154625635107386988525072275468576247775013218714463573364052891797370299403658477029611416048050192294927520061601953154764636160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (37690634260078746528646848487906173903268798116430565211080371078676017841013695149032072668397513054081702731280079035699864806709419044743350392916876984320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-76883375744714638222528163895812322108749915543682667418160206776291304702293004101375500928627217558249538758264335355399632602852168 : Int) * 489488756624399305566842188154625635107386988525072275468576247775013218714463573364052891797370299403658477029611416048050192294927520061601953154764636160 + (104856917964597066696700784121463714927471383250023987172033056955111796668517896234659759367999335253072801031055302319749230211395105244462763 : Int) * 381399309573274038348863251855315636604708137814548609708269462209425846612935230861045800377847477024018956134839530214368639525132445) * (37690634260078746528646848487906173903268798116430565211080371078676017841013695149032072668397513054081702731280079035699864806709419044743350392916876984320 : Int) = (-7597767282571470815980293089197458071677015979675059362331156428925677835186973240039544217374676519110025741728012082825763196141802832999081916425815926417 : Int) * 381399309573274038348863251855315636604708137814548609708269462209425846612935230861045800377847477024018956134839530214368639525132445 * 489488756624399305566842188154625635107386988525072275468576247775013218714463573364052891797370299403658477029611416048050192294927520061601953154764636160 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G016082P07LogY * q11EdgeS002G016082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G016082P07LogY) * q11EdgeS002G016082P07LogP6) / ((1 : Rat) - (q11EdgeS002G016082P07LogY ^ 2))))) = N3.frac (-7597767282571470815980293089197458071677015979675059362331156428925677835186973240039544217374676519110025741728012082825763196141802832999081916425815926417) (37690634260078746528646848487906173903268798116430565211080371078676017841013695149032072668397513054081702731280079035699864806709419044743350392916876984320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (37690634260078746528646848487906173903268798116430565211080371078676017841013695149032072668397513054081702731280079035699864806709419044743350392916876984320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (898780656010 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (7538126852015749305729369697581234780653759623286113042216074215735203568202739029806414533679502610816340546256015807139972961341883808948670078583375396864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7597767282571470815980293089197458071677015979675059362331156428925677835186973240039544217374676519110025741728012082825763196141802832999081916425815926417 : Int) * 898780656010 + (1 : Int) * 37690634260078746528646848487906173903268798116430565211080371078676017841013695149032072668397513054081702731280079035699864806709419044743350392916876984320) * (7538126852015749305729369697581234780653759623286113042216074215735203568202739029806414533679502610816340546256015807139972961341883808948670078583375396864 : Int) = (-1519553456505907103682027556282478020707269860982181705776753924163635225579756289407513737236909567461142431639327739710966684164149534658448284359884369437 : Int) * 37690634260078746528646848487906173903268798116430565211080371078676017841013695149032072668397513054081702731280079035699864806709419044743350392916876984320 * 898780656010 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G016082P07LogY * q11EdgeS002G016082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G016082P07LogY) * q11EdgeS002G016082P07LogP6) / ((1 : Rat) - (q11EdgeS002G016082P07LogY ^ 2))))) + ((q11EdgeS002G016082P07LogUp - q11EdgeS002G016082P07LogDown) / q11EdgeS002G016082P07LogDown)) = N3.frac (-1519553456505907103682027556282478020707269860982181705776753924163635225579756289407513737236909567461142431639327739710966684164149534658448284359884369437) (7538126852015749305729369697581234780653759623286113042216074215735203568202739029806414533679502610816340546256015807139972961341883808948670078583375396864) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G016082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (7538126852015749305729369697581234780653759623286113042216074215735203568202739029806414533679502610816340546256015807139972961341883808948670078583375396864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (3594458986289858487000164841452233686758880435603195687397038562648393425084466471579749361839057259948892853858955291337954025908414749597868956844032000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1519553456505907103682027556282478020707269860982181705776753924163635225579756289407513737236909567461142431639327739710966684164149534658448284359884369437 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 7538126852015749305729369697581234780653759623286113042216074215735203568202739029806414533679502610816340546256015807139972961341883808948670078583375396864) * (3594458986289858487000164841452233686758880435603195687397038562648393425084466471579749361839057259948892853858955291337954025908414749597868956844032000000000000000000000 : Int) = (1766909560047161872747104613675669805480499159689008081046331670050686706346993533959979445883803654542533296287338168996483493728216846884115232107795785051645734418802751 : Int) * 7538126852015749305729369697581234780653759623286113042216074215735203568202739029806414533679502610816340546256015807139972961341883808948670078583375396864 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G016082P07LogY * q11EdgeS002G016082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G016082P07LogY) * q11EdgeS002G016082P07LogP6) / ((1 : Rat) - (q11EdgeS002G016082P07LogY ^ 2))))) + ((q11EdgeS002G016082P07LogUp - q11EdgeS002G016082P07LogDown) / q11EdgeS002G016082P07LogDown)) + ((q11EdgeS002G016082P07LogK : Rat) * L2.hi)) = N3.frac (1766909560047161872747104613675669805480499159689008081046331670050686706346993533959979445883803654542533296287338168996483493728216846884115232107795785051645734418802751) (3594458986289858487000164841452233686758880435603195687397038562648393425084466471579749361839057259948892853858955291337954025908414749597868956844032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (3594458986289858487000164841452233686758880435603195687397038562648393425084466471579749361839057259948892853858955291337954025908414749597868956844032000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (540481227885 : Int) * 3594458986289858487000164841452233686758880435603195687397038562648393425084466471579749361839057259948892853858955291337954025908414749597868956844032000000000000000000000 ≤ (1766909560041622621135929659231124189766996377310726716570017192106462790935010103024348332349707892299642217926900383973386074503518148821686261232937809685173170637739969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2125398900732358074740732897719145216493329727103372516382625638315737003770304676139533932492468975227152895121849013194944433189453683016526039288530940344481333005778944 rfl
  have hInt115 : (1766909560041622621135929659231124189766996377310726716570017192106462790935010103024348332349707892299642217926900383973386074503518148821686261232937809685173170637739969 : Int) * 1099511627776 < ((540481227885 : Int)+1) * 3594458986289858487000164841452233686758880435603195687397038562648393425084466471579749361839057259948892853858955291337954025908414749597868956844032000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1469060085557500412259431943733088470265550708499823171014412924332656421314161795440215429346588284721739958737106278143009592718961066581342917555501059655518666994221055 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G016082P07LogY * q11EdgeS002G016082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G016082P07LogY) * q11EdgeS002G016082P07LogP6) / ((1 : Rat) - (q11EdgeS002G016082P07LogY ^ 2))))) + ((q11EdgeS002G016082P07LogK : Rat) * L2.lo))) = N3.frac (540481227885) 1099511627776 := root129_rdn_cert (540481227885 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3594458986289858487000164841452233686758880435603195687397038562648393425084466471579749361839057259948892853858955291337954025908414749597868956844032000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((540481227888 : Int)-1) * 3594458986289858487000164841452233686758880435603195687397038562648393425084466471579749361839057259948892853858955291337954025908414749597868956844032000000000000000000000 < (1766909560047161872747104613675669805480499159689008081046331670050686706346993533959979445883803654542533296287338168996483493728216846884115232107795785051645734418802751 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1026952483816445893985399072652285758424800500575854583317835884676985958378412052725130828759004707682285438125735599692177791141839218816375413606425678504802053076811775 rfl
  have hInt119 : (1766909560047161872747104613675669805480499159689008081046331670050686706346993533959979445883803654542533296287338168996483493728216846884115232107795785051645734418802751 : Int) * 1099511627776 ≤ (540481227888 : Int) * 3594458986289858487000164841452233686758880435603195687397038562648393425084466471579749361839057259948892853858955291337954025908414749597868956844032000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2567506502473412593014765768799947928334079935027341104079202677971407466706054418854618533080052552266607415733219691645776234766575530781493543237606321495197946923188224 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G016082P07LogY * q11EdgeS002G016082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G016082P07LogY) * q11EdgeS002G016082P07LogP6) / ((1 : Rat) - (q11EdgeS002G016082P07LogY ^ 2))))) + ((q11EdgeS002G016082P07LogUp - q11EdgeS002G016082P07LogDown) / q11EdgeS002G016082P07LogDown)) + ((q11EdgeS002G016082P07LogK : Rat) * L2.hi))) = N3.frac (540481227888) 1099511627776 := root129_rup_cert (540481227888 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G016082P07LogPositive.lo = N3.frac (540481227885) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G016082P07LogPositive.hi = N3.frac (33780076743) (68719476736) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (540481227885 : Int) * 1099511627776 = (540481227885 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G016082P07LogY * q11EdgeS002G016082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G016082P07LogY) * q11EdgeS002G016082P07LogP6) / ((1 : Rat) - (q11EdgeS002G016082P07LogY ^ 2))))) + ((q11EdgeS002G016082P07LogK : Rat) * L2.lo))) = q11EdgeS002G016082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (540481227888 : Int) * 68719476736 = (33780076743 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G016082P07LogY * q11EdgeS002G016082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G016082P07LogY) * q11EdgeS002G016082P07LogP6) / ((1 : Rat) - (q11EdgeS002G016082P07LogY ^ 2))))) + ((q11EdgeS002G016082P07LogUp - q11EdgeS002G016082P07LogDown) / q11EdgeS002G016082P07LogDown)) + ((q11EdgeS002G016082P07LogK : Rat) * L2.hi))) = q11EdgeS002G016082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G016082P07LogValue : QI := ⟨((540481227885 : Rat) / 1099511627776), ((33780076743 : Rat) / 68719476736)⟩
theorem q11EdgeS002G016082P07LogValue_exact : logI q11EdgeS002G016082P07LogArgument = q11EdgeS002G016082P07LogValue := by
  refine q11LogI082_exact q11EdgeS002G016082P07LogArgument q11EdgeS002G016082P07LogK q11EdgeS002G016082P07LogPositive q11EdgeS002G016082P07LogValue q11EdgeS002G016082P07LogK_exact q11EdgeS002G016082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082P07LogArgument = N3.frac (157632800048902494289283595748968801929) (96419018040485308103166681308625390625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (96419018040485308103166681308625390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96419018040485308103166681308625390624 rfl
  have hInt7 : (0 : Int) * 96419018040485308103166681308625390625 < (157632800048902494289283595748968801929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157632800048902494289283595748968801928 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G016082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G016082P07LogPositive.lo = N3.frac (540481227885) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G016082P07LogPositive.hi = N3.frac (33780076743) (68719476736) := rfl
  have hBridge11 : q11EdgeS002G016082P07LogValue.lo = N3.frac (540481227885) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G016082P07LogValue.hi = N3.frac (33780076743) (68719476736) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (540481227885 : Int) * 1099511627776 = (540481227885 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G016082P07LogPositive.lo = q11EdgeS002G016082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (33780076743 : Int) * 68719476736 = (33780076743 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS002G016082P07LogPositive.hi = q11EdgeS002G016082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G016082P07AtanMagnitude : Rat := ((12445201778606517827 : Rat) / 1658237841406250000)
def q11EdgeS002G016082P07AtanReduced : Rat := ((1658237841406250000 : Rat) / 12445201778606517827)
def q11EdgeS002G016082P07AtanRatio : Rat := ((-5812250412981517827 : Rat) / 51439044955832321308)
def q11EdgeS002G016082P07AtanDown : Rat := ((-31059270823 : Rat) / 274877906944)
def q11EdgeS002G016082P07AtanUp : Rat := ((-124237083291 : Rat) / 1099511627776)
def q11EdgeS002G016082P07AtanIndex : Nat := 1
theorem q11EdgeS002G016082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G016082P07AtanArgument = q11EdgeS002G016082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS002G016082P07AtanArgument = N3.frac (12445201778606517827) (1658237841406250000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1658237841406250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1658237841406249999 rfl
  have hInt5 : (0 : Int) * 1658237841406250000 ≤ (12445201778606517827 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12445201778606517827 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G016082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G016082P07AtanMagnitude = N3.frac (12445201778606517827) (1658237841406250000) := rfl
  have hInt8 : (1658237841406250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1658237841406250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12445201778606517827 : Int) * 1658237841406250000 = (12445201778606517827 : Int) * 1658237841406250000 := rfl
  have hBridge11 : q11EdgeS002G016082P07AtanArgument = q11EdgeS002G016082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G016082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS002G016082P07AtanMagnitude = q11EdgeS002G016082P07AtanReduced := by
  have hBridge1 : q11EdgeS002G016082P07AtanMagnitude = N3.frac (12445201778606517827) (1658237841406250000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1658237841406250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1658237841406249999 rfl
  have hInt5 : (1 : Int) * 1658237841406250000 < (12445201778606517827 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10786963937200267826 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G016082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1658237841406250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12445201778606517827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12445201778606517827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1658237841406250000 * (12445201778606517827 : Int) = (1658237841406250000 : Int) * 1 * (12445201778606517827 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G016082P07AtanMagnitude) = N3.frac (1658237841406250000) (12445201778606517827) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G016082P07AtanReduced = N3.frac (1658237841406250000) (12445201778606517827) := rfl
  have hInt14 : (12445201778606517827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12445201778606517827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1658237841406250000 : Int) * 12445201778606517827 = (1658237841406250000 : Int) * 12445201778606517827 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G016082P07AtanMagnitude) = q11EdgeS002G016082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G016082P07AtanIndex_exact : atIdx q11EdgeS002G016082P07AtanReduced = q11EdgeS002G016082P07AtanIndex := by
  have hBridge1 : q11EdgeS002G016082P07AtanReduced = N3.frac (1658237841406250000) (12445201778606517827) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (12445201778606517827 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12445201778606517826 rfl
  have hInt12 : (1 : Int) * 12445201778606517827 ≤ (1658237841406250000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 820700952643482173 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G016082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (12445201778606517827 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12445201778606517826 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1658237841406250000 : Int) * 8 < (3 : Int) * 12445201778606517827 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24069702604569553480 rfl
  have hBridge25 : q11EdgeS002G016082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G016082P07AtanIndex]
theorem q11EdgeS002G016082P07AtanRatio_exact : (q11EdgeS002G016082P07AtanReduced - (q11EdgeS002G016082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS002G016082P07AtanReduced * ((q11EdgeS002G016082P07AtanIndex : Rat) / 4)) = q11EdgeS002G016082P07AtanRatio := by
  have hBridge1 : q11EdgeS002G016082P07AtanReduced = N3.frac (1658237841406250000) (12445201778606517827) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G016082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G016082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G016082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G016082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12445201778606517827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49780807114426071308 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1658237841406250000 : Int) * 4 - (1 : Int) * 12445201778606517827) * (49780807114426071308 : Int) = (-5812250412981517827 : Int) * 12445201778606517827 * 4 := rfl
  have hBridge16 : (q11EdgeS002G016082P07AtanReduced - ((q11EdgeS002G016082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-5812250412981517827) (49780807114426071308) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12445201778606517827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12445201778606517827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1658237841406250000 : Int) * (1 : Int) * (12445201778606517827 : Int) = (414559460351562500 : Int) * 12445201778606517827 * 4 := rfl
  have hBridge22 : (q11EdgeS002G016082P07AtanReduced * ((q11EdgeS002G016082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (414559460351562500) (12445201778606517827) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (12445201778606517827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12445201778606517827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 12445201778606517827 + (414559460351562500 : Int) * 1) * (12445201778606517827 : Int) = (12859761238958080327 : Int) * 1 * 12445201778606517827 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G016082P07AtanReduced * ((q11EdgeS002G016082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (12859761238958080327) (12445201778606517827) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (49780807114426071308 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (12445201778606517827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (51439044955832321308 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12859761238958080327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-5812250412981517827 : Int) * 12445201778606517827 * (51439044955832321308 : Int) = (-5812250412981517827 : Int) * 49780807114426071308 * (12859761238958080327 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G016082P07AtanReduced - ((q11EdgeS002G016082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G016082P07AtanReduced * ((q11EdgeS002G016082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-5812250412981517827) (51439044955832321308) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G016082P07AtanRatio = N3.frac (-5812250412981517827) (51439044955832321308) := rfl
  have hInt35 : (51439044955832321308 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (51439044955832321308 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-5812250412981517827 : Int) * 51439044955832321308 = (-5812250412981517827 : Int) * 51439044955832321308 := rfl
  have hBridge38 : ((q11EdgeS002G016082P07AtanReduced - ((q11EdgeS002G016082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G016082P07AtanReduced * ((q11EdgeS002G016082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G016082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G016082P07AtanDown_exact : rdn q11EdgeS002G016082P07AtanRatio = q11EdgeS002G016082P07AtanDown := by
  have hBridge1 : q11EdgeS002G016082P07AtanRatio = N3.frac (-5812250412981517827) (51439044955832321308) := rfl
  have hInt2 : 0 < (51439044955832321308 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-124237083292 : Int) * 51439044955832321308 ≤ (-5812250412981517827 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19635656159770023184 rfl
  have hInt4 : (-5812250412981517827 : Int) * 1099511627776 < ((-124237083292 : Int)+1) * 51439044955832321308 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31803388796062298123 rfl
  have hBridge5 : (rdn q11EdgeS002G016082P07AtanRatio) = N3.frac (-124237083292) 1099511627776 := root129_rdn_cert (-124237083292 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G016082P07AtanDown = N3.frac (-31059270823) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-124237083292 : Int) * 274877906944 = (-31059270823 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G016082P07AtanRatio) = q11EdgeS002G016082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G016082P07AtanUp_exact : rup q11EdgeS002G016082P07AtanRatio = q11EdgeS002G016082P07AtanUp := by
  have hBridge1 : q11EdgeS002G016082P07AtanRatio = N3.frac (-5812250412981517827) (51439044955832321308) := rfl
  have hInt2 : 0 < (51439044955832321308 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-124237083291 : Int)-1) * 51439044955832321308 < (-5812250412981517827 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19635656159770023183 rfl
  have hInt4 : (-5812250412981517827 : Int) * 1099511627776 ≤ (-124237083291 : Int) * 51439044955832321308 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31803388796062298124 rfl
  have hBridge5 : (rup q11EdgeS002G016082P07AtanRatio) = N3.frac (-124237083291) 1099511627776 := root129_rup_cert (-124237083291 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G016082P07AtanUp = N3.frac (-124237083291) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-124237083291 : Int) * 1099511627776 = (-124237083291 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G016082P07AtanRatio) = q11EdgeS002G016082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G016082P07AtanH0 : Rat := ((1213851126035821922942644016657467994464463529938264655316453204939647043035390327102664941568455038383308045753308899 : Rat) / (495 * 2 ^ 380))
def q11EdgeS002G016082P07AtanH1 : Rat := ((5336950819234925243530215758936096225405273635633288904705194565443287801238226813033055667949 : Rat) / (495 * 2 ^ 304))
def q11EdgeS002G016082P07AtanH2 : Rat := ((42318934837088173341622170997859044263827995051569453610811932074573379 : Rat) / (495 * 2 ^ 228))
def q11EdgeS002G016082P07AtanH3 : Rat := ((559636258926602305312091662164281301825396763999 : Rat) / (693 * 2 ^ 152))
def q11EdgeS002G016082P07AtanH4 : Rat := ((822454396248549425734535 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G016082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G016082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G016082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G016082P07AtanP1 : Rat := ((964678304056459097329 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G016082P07AtanP2 : Rat := ((930604230317246148516608929703205494934241 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G016082P07AtanP3 : Rat := ((897733710650207471315794950983693112751787997529043929073742289 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G016082P07AtanP4 : Rat := ((866024233484354115622174109223773646498470732168594457811620304981488844712914246081 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G016082P07AtanP5 : Rat := ((835434788829481685281384594291314765207289197450360342742677993032221665258716024033831919106717835817649 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G016082P07AtanP6 : Rat := ((805925815237790431410864121646598249191300469542147863284965507973478069004546482114524520311431776372793127617464887186959521 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G016082P07AtanH6_exact : hsum (-q11EdgeS002G016082P07AtanDown ^ 2) 6 0 = q11EdgeS002G016082P07AtanH6 := by
  have hBridge1 : q11EdgeS002G016082P07AtanDown = N3.frac (-31059270823) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31059270823 : Int) * (-31059270823 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (964678304056459097329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G016082P07AtanDown * q11EdgeS002G016082P07AtanDown) = N3.frac (964678304056459097329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P07AtanDown ^ 2) = (q11EdgeS002G016082P07AtanDown * q11EdgeS002G016082P07AtanDown) := pow_two q11EdgeS002G016082P07AtanDown
  have hBridge8 : (q11EdgeS002G016082P07AtanDown ^ 2) = N3.frac (964678304056459097329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082P07AtanDown ^ 2)) = N3.frac (-964678304056459097329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (964678304056459097329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G016082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G016082P07AtanH5_exact : hsum (-q11EdgeS002G016082P07AtanDown ^ 2) 5 1 = q11EdgeS002G016082P07AtanH5 := by
  have hBridge1 : q11EdgeS002G016082P07AtanDown = N3.frac (-31059270823) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31059270823 : Int) * (-31059270823 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (964678304056459097329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G016082P07AtanDown * q11EdgeS002G016082P07AtanDown) = N3.frac (964678304056459097329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P07AtanDown ^ 2) = (q11EdgeS002G016082P07AtanDown * q11EdgeS002G016082P07AtanDown) := pow_two q11EdgeS002G016082P07AtanDown
  have hBridge8 : (q11EdgeS002G016082P07AtanDown ^ 2) = N3.frac (964678304056459097329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082P07AtanDown ^ 2)) = N3.frac (-964678304056459097329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (964678304056459097329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-964678304056459097329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G016082P07AtanDown ^ 2)) * q11EdgeS002G016082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G016082P07AtanDown ^ 2)) * q11EdgeS002G016082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G016082P07AtanDown ^ 2)) * q11EdgeS002G016082P07AtanH6)) = q11EdgeS002G016082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082P07AtanDown ^ 2) 5 0 q11EdgeS002G016082P07AtanH6 q11EdgeS002G016082P07AtanH5 q11EdgeS002G016082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_47bbde40b875b71a : q11EdgeS002G016082P07AtanH4 = N3.frac (822454396248549425734535) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G016082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P07AtanH4_exact : hsum (-q11EdgeS002G016082P07AtanDown ^ 2) 4 2 = q11EdgeS002G016082P07AtanH4 := by
  have hBridge1 : q11EdgeS002G016082P07AtanDown = N3.frac (-31059270823) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31059270823 : Int) * (-31059270823 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (964678304056459097329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G016082P07AtanDown * q11EdgeS002G016082P07AtanDown) = N3.frac (964678304056459097329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P07AtanDown ^ 2) = (q11EdgeS002G016082P07AtanDown * q11EdgeS002G016082P07AtanDown) := pow_two q11EdgeS002G016082P07AtanDown
  have hBridge8 : (q11EdgeS002G016082P07AtanDown ^ 2) = N3.frac (964678304056459097329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082P07AtanDown ^ 2)) = N3.frac (-964678304056459097329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (964678304056459097329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082P07AtanH4 = N3.frac (822454396248549425734535) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_47bbde40b875b71a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-964678304056459097329 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-964678304056459097329 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G016082P07AtanDown ^ 2)) * q11EdgeS002G016082P07AtanH5) = N3.frac (-964678304056459097329) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-964678304056459097329 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (822454396248549425734535 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G016082P07AtanDown ^ 2)) * q11EdgeS002G016082P07AtanH5)) = N3.frac (822454396248549425734535) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (822454396248549425734535 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (822454396248549425734535 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G016082P07AtanDown ^ 2)) * q11EdgeS002G016082P07AtanH5)) = q11EdgeS002G016082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082P07AtanDown ^ 2) 4 1 q11EdgeS002G016082P07AtanH5 q11EdgeS002G016082P07AtanH4 q11EdgeS002G016082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ebc7b8772e6e48e0 : q11EdgeS002G016082P07AtanH3 = N3.frac (559636258926602305312091662164281301825396763999) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G016082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P07AtanH3_exact : hsum (-q11EdgeS002G016082P07AtanDown ^ 2) 3 3 = q11EdgeS002G016082P07AtanH3 := by
  have hBridge1 : q11EdgeS002G016082P07AtanDown = N3.frac (-31059270823) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31059270823 : Int) * (-31059270823 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (964678304056459097329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G016082P07AtanDown * q11EdgeS002G016082P07AtanDown) = N3.frac (964678304056459097329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P07AtanDown ^ 2) = (q11EdgeS002G016082P07AtanDown * q11EdgeS002G016082P07AtanDown) := pow_two q11EdgeS002G016082P07AtanDown
  have hBridge8 : (q11EdgeS002G016082P07AtanDown ^ 2) = N3.frac (964678304056459097329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082P07AtanDown ^ 2)) = N3.frac (-964678304056459097329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (964678304056459097329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082P07AtanH3 = N3.frac (559636258926602305312091662164281301825396763999) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ebc7b8772e6e48e0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082P07AtanH4 = N3.frac (822454396248549425734535) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_47bbde40b875b71a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-964678304056459097329 : Int) * (822454396248549425734535 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-793403912136829655284225962531253168881557015 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082P07AtanDown ^ 2)) * q11EdgeS002G016082P07AtanH4) = N3.frac (-793403912136829655284225962531253168881557015) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-793403912136829655284225962531253168881557015 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (559636258926602305312091662164281301825396763999 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G016082P07AtanDown ^ 2)) * q11EdgeS002G016082P07AtanH4)) = N3.frac (559636258926602305312091662164281301825396763999) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (559636258926602305312091662164281301825396763999 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (559636258926602305312091662164281301825396763999 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G016082P07AtanDown ^ 2)) * q11EdgeS002G016082P07AtanH4)) = q11EdgeS002G016082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082P07AtanDown ^ 2) 3 2 q11EdgeS002G016082P07AtanH4 q11EdgeS002G016082P07AtanH3 q11EdgeS002G016082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_30f4b798f7f2ffbc : q11EdgeS002G016082P07AtanH2 = N3.frac (42318934837088173341622170997859044263827995051569453610811932074573379) (((495 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G016082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P07AtanH2_exact : hsum (-q11EdgeS002G016082P07AtanDown ^ 2) 2 4 = q11EdgeS002G016082P07AtanH2 := by
  have hBridge1 : q11EdgeS002G016082P07AtanDown = N3.frac (-31059270823) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31059270823 : Int) * (-31059270823 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (964678304056459097329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G016082P07AtanDown * q11EdgeS002G016082P07AtanDown) = N3.frac (964678304056459097329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P07AtanDown ^ 2) = (q11EdgeS002G016082P07AtanDown * q11EdgeS002G016082P07AtanDown) := pow_two q11EdgeS002G016082P07AtanDown
  have hBridge8 : (q11EdgeS002G016082P07AtanDown ^ 2) = N3.frac (964678304056459097329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082P07AtanDown ^ 2)) = N3.frac (-964678304056459097329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (964678304056459097329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082P07AtanH2 = N3.frac (42318934837088173341622170997859044263827995051569453610811932074573379) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_30f4b798f7f2ffbc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082P07AtanH3 = N3.frac (559636258926602305312091662164281301825396763999) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ebc7b8772e6e48e0
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-964678304056459097329 : Int) * (559636258926602305312091662164281301825396763999 : Int) * (((99 * 2 ^ 228 : Nat) : Int) : Int) = (-77124136735688018626076179996010144642648342746962639851237312036953 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082P07AtanDown ^ 2)) * q11EdgeS002G016082P07AtanH3) = N3.frac (-77124136735688018626076179996010144642648342746962639851237312036953) (((99 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 228 : Nat) : Int) + (-77124136735688018626076179996010144642648342746962639851237312036953 : Int) * 5) * (((495 * 2 ^ 228 : Nat) : Int) : Int) = (42318934837088173341622170997859044263827995051569453610811932074573379 : Int) * 5 * ((99 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G016082P07AtanDown ^ 2)) * q11EdgeS002G016082P07AtanH3)) = N3.frac (42318934837088173341622170997859044263827995051569453610811932074573379) (((495 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (42318934837088173341622170997859044263827995051569453610811932074573379 : Int) * ((495 * 2 ^ 228 : Nat) : Int) = (42318934837088173341622170997859044263827995051569453610811932074573379 : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G016082P07AtanDown ^ 2)) * q11EdgeS002G016082P07AtanH3)) = q11EdgeS002G016082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082P07AtanDown ^ 2) 2 3 q11EdgeS002G016082P07AtanH3 q11EdgeS002G016082P07AtanH2 q11EdgeS002G016082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c7cbde999214ee3a : q11EdgeS002G016082P07AtanH1 = N3.frac (5336950819234925243530215758936096225405273635633288904705194565443287801238226813033055667949) (((495 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G016082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P07AtanH1_exact : hsum (-q11EdgeS002G016082P07AtanDown ^ 2) 1 5 = q11EdgeS002G016082P07AtanH1 := by
  have hBridge1 : q11EdgeS002G016082P07AtanDown = N3.frac (-31059270823) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31059270823 : Int) * (-31059270823 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (964678304056459097329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G016082P07AtanDown * q11EdgeS002G016082P07AtanDown) = N3.frac (964678304056459097329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P07AtanDown ^ 2) = (q11EdgeS002G016082P07AtanDown * q11EdgeS002G016082P07AtanDown) := pow_two q11EdgeS002G016082P07AtanDown
  have hBridge8 : (q11EdgeS002G016082P07AtanDown ^ 2) = N3.frac (964678304056459097329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082P07AtanDown ^ 2)) = N3.frac (-964678304056459097329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (964678304056459097329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082P07AtanH1 = N3.frac (5336950819234925243530215758936096225405273635633288904705194565443287801238226813033055667949) (((495 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c7cbde999214ee3a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082P07AtanH2 = N3.frac (42318934837088173341622170997859044263827995051569453610811932074573379) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_30f4b798f7f2ffbc
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-964678304056459097329 : Int) * (42318934837088173341622170997859044263827995051569453610811932074573379 : Int) * (((495 * 2 ^ 304 : Nat) : Int) : Int) = (-40824158288118024218480858464662119770602923644782796974216220852278830136982091291113404691 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082P07AtanDown ^ 2)) * q11EdgeS002G016082P07AtanH2) = N3.frac (-40824158288118024218480858464662119770602923644782796974216220852278830136982091291113404691) (((495 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 304 : Nat) : Int) + (-40824158288118024218480858464662119770602923644782796974216220852278830136982091291113404691 : Int) * 3) * (((495 * 2 ^ 304 : Nat) : Int) : Int) = (5336950819234925243530215758936096225405273635633288904705194565443287801238226813033055667949 : Int) * 3 * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G016082P07AtanDown ^ 2)) * q11EdgeS002G016082P07AtanH2)) = N3.frac (5336950819234925243530215758936096225405273635633288904705194565443287801238226813033055667949) (((495 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (5336950819234925243530215758936096225405273635633288904705194565443287801238226813033055667949 : Int) * ((495 * 2 ^ 304 : Nat) : Int) = (5336950819234925243530215758936096225405273635633288904705194565443287801238226813033055667949 : Int) * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G016082P07AtanDown ^ 2)) * q11EdgeS002G016082P07AtanH2)) = q11EdgeS002G016082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082P07AtanDown ^ 2) 1 4 q11EdgeS002G016082P07AtanH2 q11EdgeS002G016082P07AtanH1 q11EdgeS002G016082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7bcb4e3f634b4291 : q11EdgeS002G016082P07AtanH0 = N3.frac (1213851126035821922942644016657467994464463529938264655316453204939647043035390327102664941568455038383308045753308899) (((495 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G016082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P07AtanH0_exact : hsum (-q11EdgeS002G016082P07AtanDown ^ 2) 0 6 = q11EdgeS002G016082P07AtanH0 := by
  have hBridge1 : q11EdgeS002G016082P07AtanDown = N3.frac (-31059270823) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31059270823 : Int) * (-31059270823 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (964678304056459097329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G016082P07AtanDown * q11EdgeS002G016082P07AtanDown) = N3.frac (964678304056459097329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P07AtanDown ^ 2) = (q11EdgeS002G016082P07AtanDown * q11EdgeS002G016082P07AtanDown) := pow_two q11EdgeS002G016082P07AtanDown
  have hBridge8 : (q11EdgeS002G016082P07AtanDown ^ 2) = N3.frac (964678304056459097329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082P07AtanDown ^ 2)) = N3.frac (-964678304056459097329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (964678304056459097329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082P07AtanH0 = N3.frac (1213851126035821922942644016657467994464463529938264655316453204939647043035390327102664941568455038383308045753308899) (((495 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_7bcb4e3f634b4291
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082P07AtanH1 = N3.frac (5336950819234925243530215758936096225405273635633288904705194565443287801238226813033055667949) (((495 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c7cbde999214ee3a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-964678304056459097329 : Int) * (5336950819234925243530215758936096225405273635633288904705194565443287801238226813033055667949 : Int) * (((495 * 2 ^ 380 : Nat) : Int) : Int) = (-5148440665132277687238786440725057630190903741760100973197122254204974270304626187963920692047039254147007696808221 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082P07AtanDown ^ 2)) * q11EdgeS002G016082P07AtanH1) = N3.frac (-5148440665132277687238786440725057630190903741760100973197122254204974270304626187963920692047039254147007696808221) (((495 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 380 : Nat) : Int) + (-5148440665132277687238786440725057630190903741760100973197122254204974270304626187963920692047039254147007696808221 : Int) * 1) * (((495 * 2 ^ 380 : Nat) : Int) : Int) = (1213851126035821922942644016657467994464463529938264655316453204939647043035390327102664941568455038383308045753308899 : Int) * 1 * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G016082P07AtanDown ^ 2)) * q11EdgeS002G016082P07AtanH1)) = N3.frac (1213851126035821922942644016657467994464463529938264655316453204939647043035390327102664941568455038383308045753308899) (((495 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1213851126035821922942644016657467994464463529938264655316453204939647043035390327102664941568455038383308045753308899 : Int) * ((495 * 2 ^ 380 : Nat) : Int) = (1213851126035821922942644016657467994464463529938264655316453204939647043035390327102664941568455038383308045753308899 : Int) * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G016082P07AtanDown ^ 2)) * q11EdgeS002G016082P07AtanH1)) = q11EdgeS002G016082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082P07AtanDown ^ 2) 0 5 q11EdgeS002G016082P07AtanH1 q11EdgeS002G016082P07AtanH0 q11EdgeS002G016082P07AtanH1_exact hBridge33
theorem q11EdgeS002G016082P07AtanP0_exact : (q11EdgeS002G016082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G016082P07AtanP0 := by
  have hBridge1 : q11EdgeS002G016082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G016082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e13697dedd11dff8 : q11EdgeS002G016082P07AtanP1 = N3.frac (964678304056459097329) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G016082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P07AtanP1_exact : (q11EdgeS002G016082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G016082P07AtanP1 := by
  have hBridge1 : q11EdgeS002G016082P07AtanP1 = N3.frac (964678304056459097329) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e13697dedd11dff8
  have hBridge2 : q11EdgeS002G016082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G016082P07AtanDown = N3.frac (-31059270823) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31059270823 : Int) * (-31059270823 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (964678304056459097329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G016082P07AtanDown * q11EdgeS002G016082P07AtanDown) = N3.frac (964678304056459097329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P07AtanDown ^ 2) = (q11EdgeS002G016082P07AtanDown * q11EdgeS002G016082P07AtanDown) := pow_two q11EdgeS002G016082P07AtanDown
  have hBridge10 : (q11EdgeS002G016082P07AtanDown ^ 2) = N3.frac (964678304056459097329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (964678304056459097329 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (964678304056459097329 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P07AtanP0 * (q11EdgeS002G016082P07AtanDown ^ 2)) = N3.frac (964678304056459097329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (964678304056459097329 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (964678304056459097329 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082P07AtanP0 * (q11EdgeS002G016082P07AtanDown ^ 2)) = q11EdgeS002G016082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P07AtanDown ^ 2) 0 q11EdgeS002G016082P07AtanP0 q11EdgeS002G016082P07AtanP1 q11EdgeS002G016082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_87961ae3bcccbe23 : q11EdgeS002G016082P07AtanP2 = N3.frac (930604230317246148516608929703205494934241) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G016082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P07AtanP2_exact : (q11EdgeS002G016082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G016082P07AtanP2 := by
  have hBridge1 : q11EdgeS002G016082P07AtanP2 = N3.frac (930604230317246148516608929703205494934241) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_87961ae3bcccbe23
  have hBridge2 : q11EdgeS002G016082P07AtanP1 = N3.frac (964678304056459097329) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e13697dedd11dff8
  have hBridge3 : q11EdgeS002G016082P07AtanDown = N3.frac (-31059270823) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31059270823 : Int) * (-31059270823 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (964678304056459097329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G016082P07AtanDown * q11EdgeS002G016082P07AtanDown) = N3.frac (964678304056459097329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P07AtanDown ^ 2) = (q11EdgeS002G016082P07AtanDown * q11EdgeS002G016082P07AtanDown) := pow_two q11EdgeS002G016082P07AtanDown
  have hBridge10 : (q11EdgeS002G016082P07AtanDown ^ 2) = N3.frac (964678304056459097329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (964678304056459097329 : Int) * (964678304056459097329 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (930604230317246148516608929703205494934241 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P07AtanP1 * (q11EdgeS002G016082P07AtanDown ^ 2)) = N3.frac (930604230317246148516608929703205494934241) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (930604230317246148516608929703205494934241 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (930604230317246148516608929703205494934241 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082P07AtanP1 * (q11EdgeS002G016082P07AtanDown ^ 2)) = q11EdgeS002G016082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P07AtanDown ^ 2) 1 q11EdgeS002G016082P07AtanP1 q11EdgeS002G016082P07AtanP2 q11EdgeS002G016082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3e2f14459510f6d8 : q11EdgeS002G016082P07AtanP3 = N3.frac (897733710650207471315794950983693112751787997529043929073742289) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G016082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P07AtanP3_exact : (q11EdgeS002G016082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G016082P07AtanP3 := by
  have hBridge1 : q11EdgeS002G016082P07AtanP3 = N3.frac (897733710650207471315794950983693112751787997529043929073742289) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_3e2f14459510f6d8
  have hBridge2 : q11EdgeS002G016082P07AtanP2 = N3.frac (930604230317246148516608929703205494934241) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_87961ae3bcccbe23
  have hBridge3 : q11EdgeS002G016082P07AtanDown = N3.frac (-31059270823) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31059270823 : Int) * (-31059270823 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (964678304056459097329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G016082P07AtanDown * q11EdgeS002G016082P07AtanDown) = N3.frac (964678304056459097329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P07AtanDown ^ 2) = (q11EdgeS002G016082P07AtanDown * q11EdgeS002G016082P07AtanDown) := pow_two q11EdgeS002G016082P07AtanDown
  have hBridge10 : (q11EdgeS002G016082P07AtanDown ^ 2) = N3.frac (964678304056459097329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (930604230317246148516608929703205494934241 : Int) * (964678304056459097329 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (897733710650207471315794950983693112751787997529043929073742289 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P07AtanP2 * (q11EdgeS002G016082P07AtanDown ^ 2)) = N3.frac (897733710650207471315794950983693112751787997529043929073742289) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (897733710650207471315794950983693112751787997529043929073742289 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (897733710650207471315794950983693112751787997529043929073742289 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082P07AtanP2 * (q11EdgeS002G016082P07AtanDown ^ 2)) = q11EdgeS002G016082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P07AtanDown ^ 2) 2 q11EdgeS002G016082P07AtanP2 q11EdgeS002G016082P07AtanP3 q11EdgeS002G016082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_630b9287733c53f4 : q11EdgeS002G016082P07AtanP4 = N3.frac (866024233484354115622174109223773646498470732168594457811620304981488844712914246081) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G016082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P07AtanP4_exact : (q11EdgeS002G016082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G016082P07AtanP4 := by
  have hBridge1 : q11EdgeS002G016082P07AtanP4 = N3.frac (866024233484354115622174109223773646498470732168594457811620304981488844712914246081) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_630b9287733c53f4
  have hBridge2 : q11EdgeS002G016082P07AtanP3 = N3.frac (897733710650207471315794950983693112751787997529043929073742289) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_3e2f14459510f6d8
  have hBridge3 : q11EdgeS002G016082P07AtanDown = N3.frac (-31059270823) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31059270823 : Int) * (-31059270823 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (964678304056459097329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G016082P07AtanDown * q11EdgeS002G016082P07AtanDown) = N3.frac (964678304056459097329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P07AtanDown ^ 2) = (q11EdgeS002G016082P07AtanDown * q11EdgeS002G016082P07AtanDown) := pow_two q11EdgeS002G016082P07AtanDown
  have hBridge10 : (q11EdgeS002G016082P07AtanDown ^ 2) = N3.frac (964678304056459097329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (897733710650207471315794950983693112751787997529043929073742289 : Int) * (964678304056459097329 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (866024233484354115622174109223773646498470732168594457811620304981488844712914246081 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P07AtanP3 * (q11EdgeS002G016082P07AtanDown ^ 2)) = N3.frac (866024233484354115622174109223773646498470732168594457811620304981488844712914246081) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (866024233484354115622174109223773646498470732168594457811620304981488844712914246081 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (866024233484354115622174109223773646498470732168594457811620304981488844712914246081 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082P07AtanP3 * (q11EdgeS002G016082P07AtanDown ^ 2)) = q11EdgeS002G016082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P07AtanDown ^ 2) 3 q11EdgeS002G016082P07AtanP3 q11EdgeS002G016082P07AtanP4 q11EdgeS002G016082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_349ab51d94cd96b6 : q11EdgeS002G016082P07AtanP5 = N3.frac (835434788829481685281384594291314765207289197450360342742677993032221665258716024033831919106717835817649) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G016082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P07AtanP5_exact : (q11EdgeS002G016082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G016082P07AtanP5 := by
  have hBridge1 : q11EdgeS002G016082P07AtanP5 = N3.frac (835434788829481685281384594291314765207289197450360342742677993032221665258716024033831919106717835817649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_349ab51d94cd96b6
  have hBridge2 : q11EdgeS002G016082P07AtanP4 = N3.frac (866024233484354115622174109223773646498470732168594457811620304981488844712914246081) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_630b9287733c53f4
  have hBridge3 : q11EdgeS002G016082P07AtanDown = N3.frac (-31059270823) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31059270823 : Int) * (-31059270823 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (964678304056459097329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G016082P07AtanDown * q11EdgeS002G016082P07AtanDown) = N3.frac (964678304056459097329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P07AtanDown ^ 2) = (q11EdgeS002G016082P07AtanDown * q11EdgeS002G016082P07AtanDown) := pow_two q11EdgeS002G016082P07AtanDown
  have hBridge10 : (q11EdgeS002G016082P07AtanDown ^ 2) = N3.frac (964678304056459097329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (866024233484354115622174109223773646498470732168594457811620304981488844712914246081 : Int) * (964678304056459097329 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (835434788829481685281384594291314765207289197450360342742677993032221665258716024033831919106717835817649 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P07AtanP4 * (q11EdgeS002G016082P07AtanDown ^ 2)) = N3.frac (835434788829481685281384594291314765207289197450360342742677993032221665258716024033831919106717835817649) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (835434788829481685281384594291314765207289197450360342742677993032221665258716024033831919106717835817649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (835434788829481685281384594291314765207289197450360342742677993032221665258716024033831919106717835817649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082P07AtanP4 * (q11EdgeS002G016082P07AtanDown ^ 2)) = q11EdgeS002G016082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P07AtanDown ^ 2) 4 q11EdgeS002G016082P07AtanP4 q11EdgeS002G016082P07AtanP5 q11EdgeS002G016082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2ee139b2cf2ecac9 : q11EdgeS002G016082P07AtanP6 = N3.frac (805925815237790431410864121646598249191300469542147863284965507973478069004546482114524520311431776372793127617464887186959521) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G016082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P07AtanP6_exact : (q11EdgeS002G016082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G016082P07AtanP6 := by
  have hBridge1 : q11EdgeS002G016082P07AtanP6 = N3.frac (805925815237790431410864121646598249191300469542147863284965507973478069004546482114524520311431776372793127617464887186959521) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_2ee139b2cf2ecac9
  have hBridge2 : q11EdgeS002G016082P07AtanP5 = N3.frac (835434788829481685281384594291314765207289197450360342742677993032221665258716024033831919106717835817649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_349ab51d94cd96b6
  have hBridge3 : q11EdgeS002G016082P07AtanDown = N3.frac (-31059270823) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31059270823 : Int) * (-31059270823 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (964678304056459097329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G016082P07AtanDown * q11EdgeS002G016082P07AtanDown) = N3.frac (964678304056459097329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P07AtanDown ^ 2) = (q11EdgeS002G016082P07AtanDown * q11EdgeS002G016082P07AtanDown) := pow_two q11EdgeS002G016082P07AtanDown
  have hBridge10 : (q11EdgeS002G016082P07AtanDown ^ 2) = N3.frac (964678304056459097329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (835434788829481685281384594291314765207289197450360342742677993032221665258716024033831919106717835817649 : Int) * (964678304056459097329 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (805925815237790431410864121646598249191300469542147863284965507973478069004546482114524520311431776372793127617464887186959521 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P07AtanP5 * (q11EdgeS002G016082P07AtanDown ^ 2)) = N3.frac (805925815237790431410864121646598249191300469542147863284965507973478069004546482114524520311431776372793127617464887186959521) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (805925815237790431410864121646598249191300469542147863284965507973478069004546482114524520311431776372793127617464887186959521 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (805925815237790431410864121646598249191300469542147863284965507973478069004546482114524520311431776372793127617464887186959521 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082P07AtanP5 * (q11EdgeS002G016082P07AtanDown ^ 2)) = q11EdgeS002G016082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P07AtanDown ^ 2) 5 q11EdgeS002G016082P07AtanP5 q11EdgeS002G016082P07AtanP6 q11EdgeS002G016082P07AtanP5_exact hBridge19
def q11EdgeS002G016082P07AtanSeries : QI := ⟨((-37032216254592128473758457376701267202160482855390129121817914938887630965758267685147139717228135701107390766543637357422760101642468623212139756586121 : Rat) / (6435 * 2 ^ 494)), ((-37032216254268006060067424217675658730728598113360798324233564001975412305212714799696519258191253105430989725096294871708407636673247143664700514433911 : Rat) / (6435 * 2 ^ 494))⟩
def q11EdgeS002G016082P07AtanShifted : QI := ⟨((4157773422783554919177605550279479656571917445552452802143743561786935698943070423957339756703771340390290775202168579391029904757820996330357474403858332908586245063 : Rat) / (613689422607421875 * 2 ^ 494)), ((4157773422814465641371255943916395173482932918691810923500747374420325288305759300014363984290292023626170543247212980065507823774229727083011457027505463947186955321 : Rat) / (613689422607421875 * 2 ^ 494))⟩
def q11EdgeS002G016082P07AtanPositive : QI := ⟨((45146705466166572115797600378562423841137492130911018119614677579348220003340920622090807755125931211773801201592108510652765814754636903298980942619506770092385606599 : Rat) / (613689422607421875 * 2 ^ 494)), ((45146705466197482838148191802834365998743355871032556125170839431419493103295630396860248132238273705677447920990383933471099095503594474819855298082968120786814264377 : Rat) / (613689422607421875 * 2 ^ 494))⟩
def q11EdgeS002G016082P07AtanValue : QI := ⟨((1581464305891 : Rat) / 1099511627776), ((1581464305893 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6b6c30b0cbfae36f : q11EdgeS002G016082P07AtanSeries.lo = N3.frac (-37032216254592128473758457376701267202160482855390129121817914938887630965758267685147139717228135701107390766543637357422760101642468623212139756586121) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G016082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_271b99b4fe0634d8 : q11EdgeS002G016082P07AtanSeries.hi = N3.frac (-37032216254268006060067424217675658730728598113360798324233564001975412305212714799696519258191253105430989725096294871708407636673247143664700514433911) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G016082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P07AtanSeries_exact : atser q11EdgeS002G016082P07AtanRatio = q11EdgeS002G016082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G016082P07AtanRatio q11EdgeS002G016082P07AtanDown q11EdgeS002G016082P07AtanUp q11EdgeS002G016082P07AtanH0 q11EdgeS002G016082P07AtanP6 q11EdgeS002G016082P07AtanSeries
    q11EdgeS002G016082P07AtanDown_exact q11EdgeS002G016082P07AtanUp_exact q11EdgeS002G016082P07AtanH0_exact q11EdgeS002G016082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082P07AtanDown = N3.frac (-31059270823) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G016082P07AtanUp = N3.frac (-124237083291) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G016082P07AtanH0 = N3.frac (1213851126035821922942644016657467994464463529938264655316453204939647043035390327102664941568455038383308045753308899) (((495 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_7bcb4e3f634b4291
  have hBridge7 : q11EdgeS002G016082P07AtanP6 = N3.frac (805925815237790431410864121646598249191300469542147863284965507973478069004546482114524520311431776372793127617464887186959521) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_2ee139b2cf2ecac9
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-31059270823 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31059270822 rfl
  have hBridge11 : q11EdgeS002G016082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-31059270823 : Int) * (1213851126035821922942644016657467994464463529938264655316453204939647043035390327102664941568455038383308045753308899 : Int) * (((495 * 2 ^ 418 : Nat) : Int) : Int) = (-37701330862350099504076217609044821665526437625759130400122466860026818879667324142996227345202115430846024675686896142416953877 : Int) * 274877906944 * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G016082P07AtanDown * q11EdgeS002G016082P07AtanH0) = N3.frac (-37701330862350099504076217609044821665526437625759130400122466860026818879667324142996227345202115430846024675686896142416953877) (((495 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G016082P07AtanDown) = N3.frac (31059270823) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-31059270823) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (31059270823 : Int) * (805925815237790431410864121646598249191300469542147863284965507973478069004546482114524520311431776372793127617464887186959521 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (25031468158717593153308034738675711718310242019076633298878522136362021246463291206286942778226923845250554359624042675832918396677355783 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G016082P07AtanDown) * q11EdgeS002G016082P07AtanP6) = N3.frac (25031468158717593153308034738675711718310242019076633298878522136362021246463291206286942778226923845250554359624042675832918396677355783) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (25031468158717593153308034738675711718310242019076633298878522136362021246463291206286942778226923845250554359624042675832918396677355783 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (25031468158717593153308034738675711718310242019076633298878522136362021246463291206286942778226923845250554359624042675832918396677355783 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G016082P07AtanDown) * q11EdgeS002G016082P07AtanP6) / (13 : Rat)) = N3.frac (25031468158717593153308034738675711718310242019076633298878522136362021246463291206286942778226923845250554359624042675832918396677355783) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-37701330862350099504076217609044821665526437625759130400122466860026818879667324142996227345202115430846024675686896142416953877 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (25031468158717593153308034738675711718310242019076633298878522136362021246463291206286942778226923845250554359624042675832918396677355783 : Int) * ((495 * 2 ^ 418 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (-37032216254592128473758457376701267202160482855390129121817914938887630965758267685147139717228135701107390766543637357422760101642468623212139756586121 : Int) * ((495 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G016082P07AtanDown * q11EdgeS002G016082P07AtanH0) - (((-q11EdgeS002G016082P07AtanDown) * q11EdgeS002G016082P07AtanP6) / (13 : Rat))) = N3.frac (-37032216254592128473758457376701267202160482855390129121817914938887630965758267685147139717228135701107390766543637357422760101642468623212139756586121) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-37701330862350099504076217609044821665526437625759130400122466860026818879667324142996227345202115430846024675686896142416953877 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (25031468158717593153308034738675711718310242019076633298878522136362021246463291206286942778226923845250554359624042675832918396677355783 : Int) * ((495 * 2 ^ 418 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (-37032216254567347320281326959479492247769193900789001982219029071921741228843269284113141058933911627756946111936839308606732299393394033999429174360951 : Int) * ((495 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G016082P07AtanDown * q11EdgeS002G016082P07AtanH0) + (((-q11EdgeS002G016082P07AtanDown) * q11EdgeS002G016082P07AtanP6) / (13 : Rat))) = N3.frac (-37032216254567347320281326959479492247769193900789001982219029071921741228843269284113141058933911627756946111936839308606732299393394033999429174360951) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-124237083291 : Int) * 274877906944 - (-31059270823 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS002G016082P07AtanUp - q11EdgeS002G016082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-37032216254567347320281326959479492247769193900789001982219029071921741228843269284113141058933911627756946111936839308606732299393394033999429174360951 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 494 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (-37032216254268006060067424217675658730728598113360798324233564001975412305212714799696519258191253105430989725096294871708407636673247143664700514433911 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G016082P07AtanDown * q11EdgeS002G016082P07AtanH0) + (((-q11EdgeS002G016082P07AtanDown) * q11EdgeS002G016082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G016082P07AtanUp - q11EdgeS002G016082P07AtanDown)) = N3.frac (-37032216254268006060067424217675658730728598113360798324233564001975412305212714799696519258191253105430989725096294871708407636673247143664700514433911) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G016082P07AtanSeries.lo = N3.frac (-37032216254592128473758457376701267202160482855390129121817914938887630965758267685147139717228135701107390766543637357422760101642468623212139756586121) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6b6c30b0cbfae36f
  have hBridge53 : q11EdgeS002G016082P07AtanSeries.hi = N3.frac (-37032216254268006060067424217675658730728598113360798324233564001975412305212714799696519258191253105430989725096294871708407636673247143664700514433911) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_271b99b4fe0634d8
  have hInt54 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-37032216254592128473758457376701267202160482855390129121817914938887630965758267685147139717228135701107390766543637357422760101642468623212139756586121 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (-37032216254592128473758457376701267202160482855390129121817914938887630965758267685147139717228135701107390766543637357422760101642468623212139756586121 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G016082P07AtanDown * q11EdgeS002G016082P07AtanH0) - (((-q11EdgeS002G016082P07AtanDown) * q11EdgeS002G016082P07AtanP6) / (13 : Rat))) = q11EdgeS002G016082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-37032216254268006060067424217675658730728598113360798324233564001975412305212714799696519258191253105430989725096294871708407636673247143664700514433911 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (-37032216254268006060067424217675658730728598113360798324233564001975412305212714799696519258191253105430989725096294871708407636673247143664700514433911 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G016082P07AtanDown * q11EdgeS002G016082P07AtanH0) + (((-q11EdgeS002G016082P07AtanDown) * q11EdgeS002G016082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G016082P07AtanUp - q11EdgeS002G016082P07AtanDown)) = q11EdgeS002G016082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_cfd1392ac0cf73ac : q11EdgeS002G016082P07AtanShifted.lo = N3.frac (4157773422783554919177605550279479656571917445552452802143743561786935698943070423957339756703771340390290775202168579391029904757820996330357474403858332908586245063) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G016082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f066707c4d7bdaf6 : q11EdgeS002G016082P07AtanShifted.hi = N3.frac (4157773422814465641371255943916395173482932918691810923500747374420325288305759300014363984290292023626170543247212980065507823774229727083011457027505463947186955321) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G016082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P07AtanShifted_exact : atanS q11EdgeS002G016082P07AtanReduced = q11EdgeS002G016082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G016082P07AtanReduced q11EdgeS002G016082P07AtanRatio q11EdgeS002G016082P07AtanIndex q11EdgeS002G016082P07AtanSeries q11EdgeS002G016082P07AtanShifted
    q11EdgeS002G016082P07AtanIndex_exact q11EdgeS002G016082P07AtanRatio_exact q11EdgeS002G016082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G016082P07AtanSeries.lo = N3.frac (-37032216254592128473758457376701267202160482855390129121817914938887630965758267685147139717228135701107390766543637357422760101642468623212139756586121) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6b6c30b0cbfae36f
  have hBridge9 : q11EdgeS002G016082P07AtanSeries.hi = N3.frac (-37032216254268006060067424217675658730728598113360798324233564001975412305212714799696519258191253105430989725096294871708407636673247143664700514433911) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_271b99b4fe0634d8
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) + (-37032216254592128473758457376701267202160482855390129121817914938887630965758267685147139717228135701107390766543637357422760101642468623212139756586121 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (4157773422783554919177605550279479656571917445552452802143743561786935698943070423957339756703771340390290775202168579391029904757820996330357474403858332908586245063 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G016082P07AtanSeries.lo) = N3.frac (4157773422783554919177605550279479656571917445552452802143743561786935698943070423957339756703771340390290775202168579391029904757820996330357474403858332908586245063) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) + (-37032216254268006060067424217675658730728598113360798324233564001975412305212714799696519258191253105430989725096294871708407636673247143664700514433911 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (4157773422814465641371255943916395173482932918691810923500747374420325288305759300014363984290292023626170543247212980065507823774229727083011457027505463947186955321 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G016082P07AtanSeries.hi) = N3.frac (4157773422814465641371255943916395173482932918691810923500747374420325288305759300014363984290292023626170543247212980065507823774229727083011457027505463947186955321) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G016082P07AtanShifted.lo = N3.frac (4157773422783554919177605550279479656571917445552452802143743561786935698943070423957339756703771340390290775202168579391029904757820996330357474403858332908586245063) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cfd1392ac0cf73ac
  have hBridge21 : q11EdgeS002G016082P07AtanShifted.hi = N3.frac (4157773422814465641371255943916395173482932918691810923500747374420325288305759300014363984290292023626170543247212980065507823774229727083011457027505463947186955321) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f066707c4d7bdaf6
  have hInt22 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (4157773422783554919177605550279479656571917445552452802143743561786935698943070423957339756703771340390290775202168579391029904757820996330357474403858332908586245063 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (4157773422783554919177605550279479656571917445552452802143743561786935698943070423957339756703771340390290775202168579391029904757820996330357474403858332908586245063 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G016082P07AtanSeries.lo) = q11EdgeS002G016082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (4157773422814465641371255943916395173482932918691810923500747374420325288305759300014363984290292023626170543247212980065507823774229727083011457027505463947186955321 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (4157773422814465641371255943916395173482932918691810923500747374420325288305759300014363984290292023626170543247212980065507823774229727083011457027505463947186955321 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G016082P07AtanSeries.hi) = q11EdgeS002G016082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G016082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_3d3897eeabcc9f71 : q11EdgeS002G016082P07AtanPositive.lo = N3.frac (45146705466166572115797600378562423841137492130911018119614677579348220003340920622090807755125931211773801201592108510652765814754636903298980942619506770092385606599) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G016082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a806fa5cff4284e7 : q11EdgeS002G016082P07AtanPositive.hi = N3.frac (45146705466197482838148191802834365998743355871032556125170839431419493103295630396860248132238273705677447920990383933471099095503594474819855298082968120786814264377) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G016082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P07AtanPositive_exact : atanP q11EdgeS002G016082P07AtanMagnitude = q11EdgeS002G016082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G016082P07AtanMagnitude q11EdgeS002G016082P07AtanReduced q11EdgeS002G016082P07AtanShifted q11EdgeS002G016082P07AtanPositive
    q11EdgeS002G016082P07AtanReduced_exact q11EdgeS002G016082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082P07AtanMagnitude = N3.frac (12445201778606517827) (1658237841406250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1658237841406250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1658237841406249999 rfl
  have hInt7 : (1 : Int) * 1658237841406250000 < (12445201778606517827 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10786963937200267826 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G016082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G016082P07AtanShifted.lo = N3.frac (4157773422783554919177605550279479656571917445552452802143743561786935698943070423957339756703771340390290775202168579391029904757820996330357474403858332908586245063) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cfd1392ac0cf73ac
  have hBridge24 : q11EdgeS002G016082P07AtanShifted.hi = N3.frac (4157773422814465641371255943916395173482932918691810923500747374420325288305759300014363984290292023626170543247212980065507823774229727083011457027505463947186955321) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f066707c4d7bdaf6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) - (4157773422814465641371255943916395173482932918691810923500747374420325288305759300014363984290292023626170543247212980065507823774229727083011457027505463947186955321 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (45146705466166572115797600378562423841137492130911018119614677579348220003340920622090807755125931211773801201592108510652765814754636903298980942619506770092385606599 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G016082P07AtanShifted.hi) = N3.frac (45146705466166572115797600378562423841137492130911018119614677579348220003340920622090807755125931211773801201592108510652765814754636903298980942619506770092385606599) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) - (4157773422783554919177605550279479656571917445552452802143743561786935698943070423957339756703771340390290775202168579391029904757820996330357474403858332908586245063 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (45146705466197482838148191802834365998743355871032556125170839431419493103295630396860248132238273705677447920990383933471099095503594474819855298082968120786814264377 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G016082P07AtanShifted.lo) = N3.frac (45146705466197482838148191802834365998743355871032556125170839431419493103295630396860248132238273705677447920990383933471099095503594474819855298082968120786814264377) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G016082P07AtanPositive.lo = N3.frac (45146705466166572115797600378562423841137492130911018119614677579348220003340920622090807755125931211773801201592108510652765814754636903298980942619506770092385606599) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3d3897eeabcc9f71
  have hBridge46 : q11EdgeS002G016082P07AtanPositive.hi = N3.frac (45146705466197482838148191802834365998743355871032556125170839431419493103295630396860248132238273705677447920990383933471099095503594474819855298082968120786814264377) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a806fa5cff4284e7
  have hInt47 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (45146705466166572115797600378562423841137492130911018119614677579348220003340920622090807755125931211773801201592108510652765814754636903298980942619506770092385606599 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (45146705466166572115797600378562423841137492130911018119614677579348220003340920622090807755125931211773801201592108510652765814754636903298980942619506770092385606599 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G016082P07AtanShifted.hi) = q11EdgeS002G016082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (45146705466197482838148191802834365998743355871032556125170839431419493103295630396860248132238273705677447920990383933471099095503594474819855298082968120786814264377 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (45146705466197482838148191802834365998743355871032556125170839431419493103295630396860248132238273705677447920990383933471099095503594474819855298082968120786814264377 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G016082P07AtanShifted.lo) = q11EdgeS002G016082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G016082P07AtanValue_exact : atanI q11EdgeS002G016082P07AtanArgument = q11EdgeS002G016082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G016082P07AtanArgument q11EdgeS002G016082P07AtanMagnitude q11EdgeS002G016082P07AtanPositive q11EdgeS002G016082P07AtanValue
    q11EdgeS002G016082P07AtanMagnitude_exact q11EdgeS002G016082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082P07AtanArgument = N3.frac (12445201778606517827) (1658237841406250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1658237841406250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1658237841406249999 rfl
  have hInt7 : (0 : Int) * 1658237841406250000 ≤ (12445201778606517827 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12445201778606517827 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G016082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G016082P07AtanPositive.lo = N3.frac (45146705466166572115797600378562423841137492130911018119614677579348220003340920622090807755125931211773801201592108510652765814754636903298980942619506770092385606599) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3d3897eeabcc9f71
  have hBridge10 : q11EdgeS002G016082P07AtanPositive.hi = N3.frac (45146705466197482838148191802834365998743355871032556125170839431419493103295630396860248132238273705677447920990383933471099095503594474819855298082968120786814264377) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a806fa5cff4284e7
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1581464305891 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) ≤ (45146705466166572115797600378562423841137492130911018119614677579348220003340920622090807755125931211773801201592108510652765814754636903298980942619506770092385606599 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 20329946044378260280451686172268955031394440806029406131128470323008073655694393567864715545082256860748821789782548408993016110951653094381774130531092214739657293824 rfl
  have hInt13 : (45146705466166572115797600378562423841137492130911018119614677579348220003340920622090807755125931211773801201592108510652765814754636903298980942619506770092385606599 : Int) * 1099511627776 < ((1581464305891 : Int)+1) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11058260082627067858517967224167021808437167081547295987275709419475156249469968565688674725563947568022250556727219744651058457011190836783815373468907785260342706175 rfl
  have hBridge14 : (rdn q11EdgeS002G016082P07AtanPositive.lo) = N3.frac (1581464305891) 1099511627776 := root129_rdn_cert (1581464305891 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1581464305893 : Int)-1) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) < (45146705466197482838148191802834365998743355871032556125170839431419493103295630396860248132238273705677447920990383933471099095503594474819855298082968120786814264377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 22928438564803693999031390169973758135050525484156754170524693880369340084935755573682315166850013380017874833433059306909685421065311701621413219825933702531280535551 rfl
  have hInt17 : (45146705466197482838148191802834365998743355871032556125170839431419493103295630396860248132238273705677447920990383933471099095503594474819855298082968120786814264377 : Int) * 1099511627776 ≤ (1581464305893 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8459767562201634139938263226462218704781082403419947947879485862113889820228606559871075103796191048753197513076708846734389146897532229544176284174066297468719464448 rfl
  have hBridge18 : (rup q11EdgeS002G016082P07AtanPositive.hi) = N3.frac (1581464305893) 1099511627776 := root129_rup_cert (1581464305893 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G016082P07AtanValue.lo = N3.frac (1581464305891) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G016082P07AtanValue.hi = N3.frac (1581464305893) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1581464305891 : Int) * 1099511627776 = (1581464305891 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G016082P07AtanPositive.lo) = q11EdgeS002G016082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1581464305893 : Int) * 1099511627776 = (1581464305893 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G016082P07AtanPositive.hi) = q11EdgeS002G016082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G016082P07 : EV := ⟨⟨((-783964900435 : Rat) / 1099511627776), ((-783964900431 : Rat) / 1099511627776)⟩, ⟨((540481227885 : Rat) / 2199023255552), ((33780076743 : Rat) / 137438953472)⟩, ⟨((1581464305891 : Rat) / 1099511627776), ((1581464305893 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G016082P07AtU_exact : edge q11EdgeS002G016082P07U q11EdgeS002G016082Y = q11EdgeS002G016082P07 := by
  refine q11Edge082_exact q11EdgeS002G016082P07U q11EdgeS002G016082Y q11EdgeS002G016082P07LogArgument q11EdgeS002G016082P07AtanArgument q11EdgeS002G016082P07LogValue q11EdgeS002G016082P07AtanValue q11EdgeS002G016082P07
    q11EdgeS002G016082P07LogArgument_exact q11EdgeS002G016082P07AtanArgument_exact q11EdgeS002G016082P07LogValue_exact q11EdgeS002G016082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082P07U = N3.frac (12445201778606517827) (9819318613859380625) := rfl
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
  have hInt17 : 0 < (9819318613859380625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9819318613859380624 rfl
  have hInt18 : (0 : Int) * 9819318613859380625 ≤ (12445201778606517827 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12445201778606517827 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G016082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15710909782175009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15710909782175008 rfl
  have hInt22 : (0 : Int) * 15710909782175009 ≤ (2653180546250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2653180546250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G016082P07LogValue.lo = N3.frac (540481227885) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G016082P07LogValue.hi = N3.frac (33780076743) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (540481227885 : Int) * (2199023255552 : Int) = (540481227885 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P07LogValue.lo) = N3.frac (540481227885) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (33780076743 : Int) * (137438953472 : Int) = (33780076743 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P07LogValue.hi) = N3.frac (33780076743) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G016082P07AtanValue.lo = N3.frac (1581464305891) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G016082P07AtanValue.hi = N3.frac (1581464305893) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((540481227885 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1658542027667 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1658542027667) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (9819318613859380625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (21592909985551407169121812480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12445201778606517827 : Int) * (-1658542027667 : Int) * (21592909985551407169121812480000 : Int) = (-20640890192615008898534762719609 : Int) * 9819318613859380625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G016082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P07LogValue.lo) - (1 : Rat))) = N3.frac (-20640890192615008898534762719609) (21592909985551407169121812480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1079645499277570358456090624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2653180546250000 : Int) * (1581464305891 : Int) * (1079645499277570358456090624 : Int) = (262244395686172529559921875 : Int) * 15710909782175009 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G016082Y * q11EdgeS002G016082P07AtanValue.lo) = N3.frac (262244395686172529559921875) (1079645499277570358456090624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (21592909985551407169121812480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1079645499277570358456090624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (21592909985551407169121812480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-20640890192615008898534762719609 : Int) * 1079645499277570358456090624 + (262244395686172529559921875 : Int) * 21592909985551407169121812480000) * (21592909985551407169121812480000 : Int) = (-15396002278891558307336325219609 : Int) * 21592909985551407169121812480000 * 1079645499277570358456090624 := rfl
  have hBridge57 : ((q11EdgeS002G016082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082P07AtanValue.lo)) = N3.frac (-15396002278891558307336325219609) (21592909985551407169121812480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((33780076743 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-103658876729 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P07LogValue.hi) - (1 : Rat)) = N3.frac (-103658876729) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (9819318613859380625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1349556874096962948070113280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12445201778606517827 : Int) * (-103658876729 : Int) * (1349556874096962948070113280000 : Int) = (-1290055637036104580824933947883 : Int) * 9819318613859380625 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS002G016082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P07LogValue.hi) - (1 : Rat))) = N3.frac (-1290055637036104580824933947883) (1349556874096962948070113280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1079645499277570358456090624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2653180546250000 : Int) * (1581464305893 : Int) * (1079645499277570358456090624 : Int) = (262244395686504177128203125 : Int) * 15710909782175009 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G016082Y * q11EdgeS002G016082P07AtanValue.hi) = N3.frac (262244395686504177128203125) (1079645499277570358456090624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1349556874096962948070113280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1079645499277570358456090624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1349556874096962948070113280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1290055637036104580824933947883 : Int) * 1079645499277570358456090624 + (262244395686504177128203125 : Int) * 1349556874096962948070113280000) * (1349556874096962948070113280000 : Int) = (-962250142427974359414680041633 : Int) * 1349556874096962948070113280000 * 1079645499277570358456090624 := rfl
  have hBridge77 : ((q11EdgeS002G016082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082P07AtanValue.hi)) = N3.frac (-962250142427974359414680041633) (1349556874096962948070113280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (21592909985551407169121812480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-783964900435 : Int) * 21592909985551407169121812480000 ≤ (-15396002278891558307336325219609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17663410430148702363528164540416 rfl
  have hInt80 : (-15396002278891558307336325219609 : Int) * 1099511627776 < ((-783964900435 : Int)+1) * 21592909985551407169121812480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3929499555402704805593647939583 rfl
  have hBridge81 : (rdn ((q11EdgeS002G016082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082P07AtanValue.lo))) = N3.frac (-783964900435) 1099511627776 := root129_rdn_cert (-783964900435 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1349556874096962948070113280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-783964900431 : Int)-1) * 1349556874096962948070113280000 < (-962250142427974359414680041633 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76788738953820944041657761791 rfl
  have hInt84 : (-962250142427974359414680041633 : Int) * 1099511627776 ≤ (-783964900431 : Int) * 1349556874096962948070113280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1272768135143142004028455518208 rfl
  have hBridge85 : (rup ((q11EdgeS002G016082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082P07AtanValue.hi))) = N3.frac (-783964900431) 1099511627776 := root129_rup_cert (-783964900431 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G016082P07.g.lo = N3.frac (-783964900435) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-783964900435 : Int) * 1099511627776 = (-783964900435 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G016082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082P07AtanValue.lo))) = q11EdgeS002G016082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G016082P07.g.hi = N3.frac (-783964900431) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-783964900431 : Int) * 1099511627776 = (-783964900431 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G016082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082P07AtanValue.hi))) = q11EdgeS002G016082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G016082P07.l.lo = N3.frac (540481227885) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (540481227885 : Int) * 2199023255552 = (540481227885 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P07LogValue.lo) = q11EdgeS002G016082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G016082P07.l.hi = N3.frac (33780076743) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (33780076743 : Int) * 137438953472 = (33780076743 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P07LogValue.hi) = q11EdgeS002G016082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G016082P07.a.lo = N3.frac (1581464305891) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1581464305891 : Int) * 1099511627776 = (1581464305891 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G016082P07AtanValue.lo = q11EdgeS002G016082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G016082P07.a.hi = N3.frac (1581464305893) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1581464305893 : Int) * 1099511627776 = (1581464305893 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G016082P07AtanValue.hi = q11EdgeS002G016082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G016082P07_exact : edge (q11EdgeS002G016082X - pinnedEdge 7) q11EdgeS002G016082Y = q11EdgeS002G016082P07 := by
  rw [q11EdgeS002G016082P07U_exact]
  exact q11EdgeS002G016082P07AtU_exact

end Li2Lean.P0.Q11Data
end
