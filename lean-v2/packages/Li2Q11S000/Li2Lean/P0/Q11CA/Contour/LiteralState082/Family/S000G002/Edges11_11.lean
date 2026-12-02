/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G002.Coordinates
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
def q11EdgeS000G002082F02U : Rat := ((6133010799451343451629 : Rat) / 1250004595902350605000)
def q11EdgeS000G002082F02LogArgument : Rat := ((37613851592901202936601518194470379462753641 : Rat) / 1562511489776998830916296564343866025000000)
def q11EdgeS000G002082F02AtanArgument : Rat := ((6133010799451343451629 : Rat) / 5488780775000000000)
theorem q11EdgeS000G002082F02U_exact : q11EdgeS000G002082X + frequencyEdge 2 = q11EdgeS000G002082F02U := by
  have hBridge1 : q11EdgeS000G002082X = N3.frac (3007999309695466939129) (1250004595902350605000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007999309695466939129 : Int) * 2 + (5 : Int) * 1250004595902350605000) * (1250004595902350605000 : Int) = (6133010799451343451629 : Int) * 1250004595902350605000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G002082X + frequencyEdge 2) = N3.frac (6133010799451343451629) (1250004595902350605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G002082F02U = N3.frac (6133010799451343451629) (1250004595902350605000) := rfl
  have hInt9 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6133010799451343451629 : Int) * 1250004595902350605000 = (6133010799451343451629 : Int) * 1250004595902350605000 := rfl
  have hBridge12 : (q11EdgeS000G002082X + frequencyEdge 2) = q11EdgeS000G002082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G002082F02LogArgument_exact : q11EdgeS000G002082F02U ^ 2 + q11EdgeS000G002082Y ^ 2 = q11EdgeS000G002082F02LogArgument := by
  have hBridge1 : q11EdgeS000G002082F02U = N3.frac (6133010799451343451629) (1250004595902350605000) := rfl
  have hInt2 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6133010799451343451629 : Int) * (6133010799451343451629 : Int) * (1562511489776998830916296564343866025000000 : Int) = (37613821466186806927000893194470379462753641 : Int) * 1250004595902350605000 * 1250004595902350605000 := rfl
  have hBridge6 : (q11EdgeS000G002082F02U * q11EdgeS000G002082F02U) = N3.frac (37613821466186806927000893194470379462753641) (1562511489776998830916296564343866025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F02U ^ 2) = (q11EdgeS000G002082F02U * q11EdgeS000G002082F02U) := pow_two q11EdgeS000G002082F02U
  have hBridge8 : (q11EdgeS000G002082F02U ^ 2) = N3.frac (37613821466186806927000893194470379462753641) (1562511489776998830916296564343866025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082Y = N3.frac (1097756155000000) (250000919180470121) := rfl
  have hInt10 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62500459591079953236651862573754641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1097756155000000 : Int) * (1097756155000000 : Int) * (62500459591079953236651862573754641 : Int) = (1205068575840384025000000000000 : Int) * 250000919180470121 * 250000919180470121 := rfl
  have hBridge14 : (q11EdgeS000G002082Y * q11EdgeS000G002082Y) = N3.frac (1205068575840384025000000000000) (62500459591079953236651862573754641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G002082Y ^ 2) = (q11EdgeS000G002082Y * q11EdgeS000G002082Y) := pow_two q11EdgeS000G002082Y
  have hBridge16 : (q11EdgeS000G002082Y ^ 2) = N3.frac (1205068575840384025000000000000) (62500459591079953236651862573754641) := hBridge15.trans hBridge14
  have hInt17 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62500459591079953236651862573754641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((37613821466186806927000893194470379462753641 : Int) * 62500459591079953236651862573754641 + (1205068575840384025000000000000 : Int) * 1562511489776998830916296564343866025000000) * (1562511489776998830916296564343866025000000 : Int) = (37613851592901202936601518194470379462753641 : Int) * 1562511489776998830916296564343866025000000 * 62500459591079953236651862573754641 := rfl
  have hBridge21 : ((q11EdgeS000G002082F02U ^ 2) + (q11EdgeS000G002082Y ^ 2)) = N3.frac (37613851592901202936601518194470379462753641) (1562511489776998830916296564343866025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G002082F02LogArgument = N3.frac (37613851592901202936601518194470379462753641) (1562511489776998830916296564343866025000000) := rfl
  have hInt23 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37613851592901202936601518194470379462753641 : Int) * 1562511489776998830916296564343866025000000 = (37613851592901202936601518194470379462753641 : Int) * 1562511489776998830916296564343866025000000 := rfl
  have hBridge26 : ((q11EdgeS000G002082F02U ^ 2) + (q11EdgeS000G002082Y ^ 2)) = q11EdgeS000G002082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G002082F02AtanArgument_exact : q11EdgeS000G002082F02U / q11EdgeS000G002082Y = q11EdgeS000G002082F02AtanArgument := by
  have hBridge1 : q11EdgeS000G002082F02U = N3.frac (6133010799451343451629) (1250004595902350605000) := rfl
  have hBridge2 : q11EdgeS000G002082Y = N3.frac (1097756155000000) (250000919180470121) := rfl
  have hInt3 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1097756155000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6133010799451343451629 : Int) * 250000919180470121 * (5488780775000000000 : Int) = (6133010799451343451629 : Int) * 1250004595902350605000 * (1097756155000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G002082F02U / q11EdgeS000G002082Y) = N3.frac (6133010799451343451629) (5488780775000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G002082F02AtanArgument = N3.frac (6133010799451343451629) (5488780775000000000) := rfl
  have hInt10 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6133010799451343451629 : Int) * 5488780775000000000 = (6133010799451343451629 : Int) * 5488780775000000000 := rfl
  have hBridge13 : (q11EdgeS000G002082F02U / q11EdgeS000G002082Y) = q11EdgeS000G002082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G002082F02LogK : Int := 5
def q11EdgeS000G002082F02LogDown : Rat := ((413565630781 : Rat) / 549755813888)
def q11EdgeS000G002082F02LogUp : Rat := ((827131261563 : Rat) / 1099511627776)
def q11EdgeS000G002082F02LogY : Rat := ((-136190183107 : Rat) / 963321444669)
theorem q11EdgeS000G002082F02LogK_exact : logRed q11EdgeS000G002082F02LogArgument = q11EdgeS000G002082F02LogK := by
  have hBridge1 : q11EdgeS000G002082F02LogArgument = N3.frac (37613851592901202936601518194470379462753641) (1562511489776998830916296564343866025000000) := rfl
  have hInt2 : (1562511489776998830916296564343866025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (607557800268923264236876323242993080711961 : Int) * 37613851592901202936601518194470379462753641 + (-14625549369039394924505025987506808140545113 : Int) * 1562511489776998830916296564343866025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G002082F02LogArgument.num = (37613851592901202936601518194470379462753641 : Int) ∧ q11EdgeS000G002082F02LogArgument.den = (1562511489776998830916296564343866025000000 : Nat) := N3.canonical hInt2 (607557800268923264236876323242993080711961) (-14625549369039394924505025987506808140545113) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 37613851592901202936601518194470379462753641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (37613851592901202936601518194470379462753641 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 37613851592901202936601518194470379462753641 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1562511489776998830916296564343866025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1562511489776998830916296564343866025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1562511489776998830916296564343866025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25000183836431981294660745029501856400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37613851592901202936601518194470379462753641 : Int) * 1 * (25000183836431981294660745029501856400000000 : Int) = (37613851592901202936601518194470379462753641 : Int) * 1562511489776998830916296564343866025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G002082F02LogArgument / pow2z (4 : Int)) = N3.frac (37613851592901202936601518194470379462753641) (25000183836431981294660745029501856400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25000183836431981294660745029501856400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25000183836431981294660745029501856399999999 rfl
  have hInt41 : (4 : Int) * 25000183836431981294660745029501856400000000 < (37613851592901202936601518194470379462753641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12840819432975683631161574465403712788260922 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G002082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G002082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G002082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 37613851592901202936601518194470379462753641 : Int) - (Nat.log2 1562511489776998830916296564343866025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G002082F02LogArgument (4) he hBridge42
theorem q11EdgeS000G002082F02LogDown_exact : rdn (q11EdgeS000G002082F02LogArgument / pow2z q11EdgeS000G002082F02LogK) = q11EdgeS000G002082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G002082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G002082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G002082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082F02LogArgument = N3.frac (37613851592901202936601518194470379462753641) (1562511489776998830916296564343866025000000) := rfl
  have hInt10 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50000367672863962589321490059003712800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37613851592901202936601518194470379462753641 : Int) * 1 * (50000367672863962589321490059003712800000000 : Int) = (37613851592901202936601518194470379462753641 : Int) * 1562511489776998830916296564343866025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082F02LogArgument / pow2z q11EdgeS000G002082F02LogK) = N3.frac (37613851592901202936601518194470379462753641) (50000367672863962589321490059003712800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50000367672863962589321490059003712800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (827131261562 : Int) * 50000367672863962589321490059003712800000000 ≤ (37613851592901202936601518194470379462753641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15880637059390417373624660202728785580732416 rfl
  have hInt18 : (37613851592901202936601518194470379462753641 : Int) * 1099511627776 < ((827131261562 : Int)+1) * 50000367672863962589321490059003712800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34119730613473545215696829856274927219267583 rfl
  have hBridge19 : (rdn (q11EdgeS000G002082F02LogArgument / pow2z q11EdgeS000G002082F02LogK)) = N3.frac (827131261562) 1099511627776 := root129_rdn_cert (827131261562 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G002082F02LogDown = N3.frac (413565630781) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (827131261562 : Int) * 549755813888 = (413565630781 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G002082F02LogArgument / pow2z q11EdgeS000G002082F02LogK)) = q11EdgeS000G002082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G002082F02LogUp_exact : rup (q11EdgeS000G002082F02LogArgument / pow2z q11EdgeS000G002082F02LogK) = q11EdgeS000G002082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G002082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G002082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G002082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082F02LogArgument = N3.frac (37613851592901202936601518194470379462753641) (1562511489776998830916296564343866025000000) := rfl
  have hInt10 : (1562511489776998830916296564343866025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50000367672863962589321490059003712800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37613851592901202936601518194470379462753641 : Int) * 1 * (50000367672863962589321490059003712800000000 : Int) = (37613851592901202936601518194470379462753641 : Int) * 1562511489776998830916296564343866025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082F02LogArgument / pow2z q11EdgeS000G002082F02LogK) = N3.frac (37613851592901202936601518194470379462753641) (50000367672863962589321490059003712800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50000367672863962589321490059003712800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((827131261563 : Int)-1) * 50000367672863962589321490059003712800000000 < (37613851592901202936601518194470379462753641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15880637059390417373624660202728785580732415 rfl
  have hInt18 : (37613851592901202936601518194470379462753641 : Int) * 1099511627776 ≤ (827131261563 : Int) * 50000367672863962589321490059003712800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34119730613473545215696829856274927219267584 rfl
  have hBridge19 : (rup (q11EdgeS000G002082F02LogArgument / pow2z q11EdgeS000G002082F02LogK)) = N3.frac (827131261563) 1099511627776 := root129_rup_cert (827131261563 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G002082F02LogUp = N3.frac (827131261563) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (827131261563 : Int) * 1099511627776 = (827131261563 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G002082F02LogArgument / pow2z q11EdgeS000G002082F02LogK)) = q11EdgeS000G002082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G002082F02LogY_exact : logCoordinate q11EdgeS000G002082F02LogDown = q11EdgeS000G002082F02LogY := by
  have hBridge1 : q11EdgeS000G002082F02LogDown = N3.frac (413565630781) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((413565630781 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-136190183107 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G002082F02LogDown - (1 : Rat)) = N3.frac (-136190183107) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((413565630781 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (963321444669 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G002082F02LogDown + (1 : Rat)) = N3.frac (963321444669) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (963321444669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (963321444669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-136190183107 : Int) * 549755813888 * (963321444669 : Int) = (-136190183107 : Int) * 549755813888 * (963321444669 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G002082F02LogDown - (1 : Rat)) / (q11EdgeS000G002082F02LogDown + (1 : Rat))) = N3.frac (-136190183107) (963321444669) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G002082F02LogDown = ((q11EdgeS000G002082F02LogDown - (1 : Rat)) / (q11EdgeS000G002082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G002082F02LogDown = N3.frac (-136190183107) (963321444669) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G002082F02LogY = N3.frac (-136190183107) (963321444669) := rfl
  have hInt23 : (963321444669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (963321444669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-136190183107 : Int) * 963321444669 = (-136190183107 : Int) * 963321444669 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G002082F02LogDown = q11EdgeS000G002082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G002082F02LogH0 : Rat := ((8083098461451572937462181672707499599496605267319320084242217469175415367223448431030549065807165215616897873903727073644 : Rat) / 8028955902276227929886484204924345128616547780597861870384308728225340173530998200525860057507382201617727368974356094345)
def q11EdgeS000G002082F02LogH1 : Rat := ((2919087897116280122131890563171235630160122973266986652154364773966076079338107060471335769136651 : Rat) / 8652002097061022637363201958882308379547470015828516963885939321258148573863676466991589495078145)
def q11EdgeS000G002082F02LogH2 : Rat := ((1891720983743561189534410820083017047166234127827234701984826988039616864 : Rat) / 9323396615782402990108898200709268084544734761559759165488214305781813945)
def q11EdgeS000G002082F02LogH3 : Rat := ((291589408923318682667271624581289392323613324935 : Rat) / 2009378256732285144781932166536322671884772476349)
def q11EdgeS000G002082F02LogH4 : Rat := ((34931987061021296994196 : Rat) / 309329401919723076173187)
def q11EdgeS000G002082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G002082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G002082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G002082F02LogP1 : Rat := ((18547765974718188173449 : Rat) / 927988205759169228519561)
def q11EdgeS000G002082F02LogP2 : Rat := ((344019622652913741009368939101134010908555601 : Rat) / 861162110028122204906542357086995430807759632721)
def q11EdgeS000G002082F02LogP3 : Rat := ((6380795451677103921874331967225763676313050752893907162049048437849 : Rat) / 799148281352777399152191274346508692960977265276550785613275511924155481)
def q11EdgeS000G002082F02LogP4 : Rat := ((118349500770253161187594354975075583563743294673166094479109954170206521299653300108471201 : Rat) / 741600179748087654631131596475626432532640287071015739761651941822127020616886554313564813863841)
def q11EdgeS000G002082F02LogP5 : Rat := ((2195118843511385586227989144547821096339684400289968100892547390590604861387350459736018968268582739418009342249 : Rat) / 688196220195105251133127217564943868167132666908388160318655033847886300588371274330788004929204188710090917340659093801)
def q11EdgeS000G002082F02LogP6 : Rat := ((40714550596143216650558463341293669359931573935809892674377560677717402569184222965844870696622046508916693168654671698331427215746801 : Rat) / 638637975589097865340700921907008125514719270106213711136566714819756888135027543030281957260858661155901220996189900991040141561514935062341361)
theorem q11EdgeS000G002082F02LogH6_exact : hsum (q11EdgeS000G002082F02LogY ^ 2) 6 0 = q11EdgeS000G002082F02LogH6 := by
  have hBridge1 : q11EdgeS000G002082F02LogY = N3.frac (-136190183107) (963321444669) := rfl
  have hInt2 : (963321444669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963321444669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927988205759169228519561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136190183107 : Int) * (-136190183107 : Int) * (927988205759169228519561 : Int) = (18547765974718188173449 : Int) * 963321444669 * 963321444669 := rfl
  have hBridge6 : (q11EdgeS000G002082F02LogY * q11EdgeS000G002082F02LogY) = N3.frac (18547765974718188173449) (927988205759169228519561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F02LogY ^ 2) = (q11EdgeS000G002082F02LogY * q11EdgeS000G002082F02LogY) := pow_two q11EdgeS000G002082F02LogY
  have hBridge8 : (q11EdgeS000G002082F02LogY ^ 2) = N3.frac (18547765974718188173449) (927988205759169228519561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G002082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G002082F02LogH5_exact : hsum (q11EdgeS000G002082F02LogY ^ 2) 5 1 = q11EdgeS000G002082F02LogH5 := by
  have hBridge1 : q11EdgeS000G002082F02LogY = N3.frac (-136190183107) (963321444669) := rfl
  have hInt2 : (963321444669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963321444669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927988205759169228519561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136190183107 : Int) * (-136190183107 : Int) * (927988205759169228519561 : Int) = (18547765974718188173449 : Int) * 963321444669 * 963321444669 := rfl
  have hBridge6 : (q11EdgeS000G002082F02LogY * q11EdgeS000G002082F02LogY) = N3.frac (18547765974718188173449) (927988205759169228519561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F02LogY ^ 2) = (q11EdgeS000G002082F02LogY * q11EdgeS000G002082F02LogY) := pow_two q11EdgeS000G002082F02LogY
  have hBridge8 : (q11EdgeS000G002082F02LogY ^ 2) = N3.frac (18547765974718188173449) (927988205759169228519561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (927988205759169228519561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18547765974718188173449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 927988205759169228519561 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G002082F02LogY ^ 2) * q11EdgeS000G002082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G002082F02LogY ^ 2) * q11EdgeS000G002082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G002082F02LogY ^ 2) * q11EdgeS000G002082F02LogH6)) = q11EdgeS000G002082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082F02LogY ^ 2) 5 0 q11EdgeS000G002082F02LogH6 q11EdgeS000G002082F02LogH5 q11EdgeS000G002082F02LogH6_exact hBridge32
theorem q11EdgeS000G002082F02LogH4_exact : hsum (q11EdgeS000G002082F02LogY ^ 2) 4 2 = q11EdgeS000G002082F02LogH4 := by
  have hBridge1 : q11EdgeS000G002082F02LogY = N3.frac (-136190183107) (963321444669) := rfl
  have hInt2 : (963321444669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963321444669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927988205759169228519561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136190183107 : Int) * (-136190183107 : Int) * (927988205759169228519561 : Int) = (18547765974718188173449 : Int) * 963321444669 * 963321444669 := rfl
  have hBridge6 : (q11EdgeS000G002082F02LogY * q11EdgeS000G002082F02LogY) = N3.frac (18547765974718188173449) (927988205759169228519561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F02LogY ^ 2) = (q11EdgeS000G002082F02LogY * q11EdgeS000G002082F02LogY) := pow_two q11EdgeS000G002082F02LogY
  have hBridge8 : (q11EdgeS000G002082F02LogY ^ 2) = N3.frac (18547765974718188173449) (927988205759169228519561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082F02LogH4 = N3.frac (34931987061021296994196) (309329401919723076173187) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (927988205759169228519561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (927988205759169228519561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18547765974718188173449 : Int) * (1 : Int) * (927988205759169228519561 : Int) = (1686160543156198924859 : Int) * 927988205759169228519561 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G002082F02LogY ^ 2) * q11EdgeS000G002082F02LogH5) = N3.frac (1686160543156198924859) (927988205759169228519561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (927988205759169228519561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (309329401919723076173187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 927988205759169228519561 + (1686160543156198924859 : Int) * 9) * (309329401919723076173187 : Int) = (34931987061021296994196 : Int) * 9 * 927988205759169228519561 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G002082F02LogY ^ 2) * q11EdgeS000G002082F02LogH5)) = N3.frac (34931987061021296994196) (309329401919723076173187) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (309329401919723076173187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (309329401919723076173187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34931987061021296994196 : Int) * 309329401919723076173187 = (34931987061021296994196 : Int) * 309329401919723076173187 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G002082F02LogY ^ 2) * q11EdgeS000G002082F02LogH5)) = q11EdgeS000G002082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082F02LogY ^ 2) 4 1 q11EdgeS000G002082F02LogH5 q11EdgeS000G002082F02LogH4 q11EdgeS000G002082F02LogH5_exact hBridge32
theorem q11EdgeS000G002082F02LogH3_exact : hsum (q11EdgeS000G002082F02LogY ^ 2) 3 3 = q11EdgeS000G002082F02LogH3 := by
  have hBridge1 : q11EdgeS000G002082F02LogY = N3.frac (-136190183107) (963321444669) := rfl
  have hInt2 : (963321444669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963321444669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927988205759169228519561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136190183107 : Int) * (-136190183107 : Int) * (927988205759169228519561 : Int) = (18547765974718188173449 : Int) * 963321444669 * 963321444669 := rfl
  have hBridge6 : (q11EdgeS000G002082F02LogY * q11EdgeS000G002082F02LogY) = N3.frac (18547765974718188173449) (927988205759169228519561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F02LogY ^ 2) = (q11EdgeS000G002082F02LogY * q11EdgeS000G002082F02LogY) := pow_two q11EdgeS000G002082F02LogY
  have hBridge8 : (q11EdgeS000G002082F02LogY ^ 2) = N3.frac (18547765974718188173449) (927988205759169228519561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082F02LogH3 = N3.frac (291589408923318682667271624581289392323613324935) (2009378256732285144781932166536322671884772476349) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082F02LogH4 = N3.frac (34931987061021296994196) (309329401919723076173187) := rfl
  have hInt19 : (927988205759169228519561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (309329401919723076173187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (287054036676040734968847452362331810269253210907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18547765974718188173449 : Int) * (34931987061021296994196 : Int) * (287054036676040734968847452362331810269253210907 : Int) = (647910321039706814060596031279654579194302004 : Int) * 927988205759169228519561 * 309329401919723076173187 := rfl
  have hBridge23 : ((q11EdgeS000G002082F02LogY ^ 2) * q11EdgeS000G002082F02LogH4) = N3.frac (647910321039706814060596031279654579194302004) (287054036676040734968847452362331810269253210907) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (287054036676040734968847452362331810269253210907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2009378256732285144781932166536322671884772476349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 287054036676040734968847452362331810269253210907 + (647910321039706814060596031279654579194302004 : Int) * 7) * (2009378256732285144781932166536322671884772476349 : Int) = (291589408923318682667271624581289392323613324935 : Int) * 7 * 287054036676040734968847452362331810269253210907 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G002082F02LogY ^ 2) * q11EdgeS000G002082F02LogH4)) = N3.frac (291589408923318682667271624581289392323613324935) (2009378256732285144781932166536322671884772476349) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2009378256732285144781932166536322671884772476349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2009378256732285144781932166536322671884772476349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (291589408923318682667271624581289392323613324935 : Int) * 2009378256732285144781932166536322671884772476349 = (291589408923318682667271624581289392323613324935 : Int) * 2009378256732285144781932166536322671884772476349 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G002082F02LogY ^ 2) * q11EdgeS000G002082F02LogH4)) = q11EdgeS000G002082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082F02LogY ^ 2) 3 2 q11EdgeS000G002082F02LogH4 q11EdgeS000G002082F02LogH3 q11EdgeS000G002082F02LogH4_exact hBridge32
theorem q11EdgeS000G002082F02LogH2_exact : hsum (q11EdgeS000G002082F02LogY ^ 2) 2 4 = q11EdgeS000G002082F02LogH2 := by
  have hBridge1 : q11EdgeS000G002082F02LogY = N3.frac (-136190183107) (963321444669) := rfl
  have hInt2 : (963321444669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963321444669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927988205759169228519561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136190183107 : Int) * (-136190183107 : Int) * (927988205759169228519561 : Int) = (18547765974718188173449 : Int) * 963321444669 * 963321444669 := rfl
  have hBridge6 : (q11EdgeS000G002082F02LogY * q11EdgeS000G002082F02LogY) = N3.frac (18547765974718188173449) (927988205759169228519561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F02LogY ^ 2) = (q11EdgeS000G002082F02LogY * q11EdgeS000G002082F02LogY) := pow_two q11EdgeS000G002082F02LogY
  have hBridge8 : (q11EdgeS000G002082F02LogY ^ 2) = N3.frac (18547765974718188173449) (927988205759169228519561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082F02LogH2 = N3.frac (1891720983743561189534410820083017047166234127827234701984826988039616864) (9323396615782402990108898200709268084544734761559759165488214305781813945) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082F02LogH3 = N3.frac (291589408923318682667271624581289392323613324935) (2009378256732285144781932166536322671884772476349) := rfl
  have hInt19 : (927988205759169228519561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2009378256732285144781932166536322671884772476349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1864679323156480598021779640141853616908946952311951833097642861156362789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18547765974718188173449 : Int) * (291589408923318682667271624581289392323613324935 : Int) * (1864679323156480598021779640141853616908946952311951833097642861156362789 : Int) = (5408332117416118302526235988232686051457435103056573777436825376650815 : Int) * 927988205759169228519561 * 2009378256732285144781932166536322671884772476349 := rfl
  have hBridge23 : ((q11EdgeS000G002082F02LogY ^ 2) * q11EdgeS000G002082F02LogH3) = N3.frac (5408332117416118302526235988232686051457435103056573777436825376650815) (1864679323156480598021779640141853616908946952311951833097642861156362789) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1864679323156480598021779640141853616908946952311951833097642861156362789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9323396615782402990108898200709268084544734761559759165488214305781813945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1864679323156480598021779640141853616908946952311951833097642861156362789 + (5408332117416118302526235988232686051457435103056573777436825376650815 : Int) * 5) * (9323396615782402990108898200709268084544734761559759165488214305781813945 : Int) = (1891720983743561189534410820083017047166234127827234701984826988039616864 : Int) * 5 * 1864679323156480598021779640141853616908946952311951833097642861156362789 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G002082F02LogY ^ 2) * q11EdgeS000G002082F02LogH3)) = N3.frac (1891720983743561189534410820083017047166234127827234701984826988039616864) (9323396615782402990108898200709268084544734761559759165488214305781813945) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9323396615782402990108898200709268084544734761559759165488214305781813945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9323396615782402990108898200709268084544734761559759165488214305781813945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1891720983743561189534410820083017047166234127827234701984826988039616864 : Int) * 9323396615782402990108898200709268084544734761559759165488214305781813945 = (1891720983743561189534410820083017047166234127827234701984826988039616864 : Int) * 9323396615782402990108898200709268084544734761559759165488214305781813945 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G002082F02LogY ^ 2) * q11EdgeS000G002082F02LogH3)) = q11EdgeS000G002082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082F02LogY ^ 2) 2 3 q11EdgeS000G002082F02LogH3 q11EdgeS000G002082F02LogH2 q11EdgeS000G002082F02LogH3_exact hBridge32
theorem q11EdgeS000G002082F02LogH1_exact : hsum (q11EdgeS000G002082F02LogY ^ 2) 1 5 = q11EdgeS000G002082F02LogH1 := by
  have hBridge1 : q11EdgeS000G002082F02LogY = N3.frac (-136190183107) (963321444669) := rfl
  have hInt2 : (963321444669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963321444669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927988205759169228519561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136190183107 : Int) * (-136190183107 : Int) * (927988205759169228519561 : Int) = (18547765974718188173449 : Int) * 963321444669 * 963321444669 := rfl
  have hBridge6 : (q11EdgeS000G002082F02LogY * q11EdgeS000G002082F02LogY) = N3.frac (18547765974718188173449) (927988205759169228519561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F02LogY ^ 2) = (q11EdgeS000G002082F02LogY * q11EdgeS000G002082F02LogY) := pow_two q11EdgeS000G002082F02LogY
  have hBridge8 : (q11EdgeS000G002082F02LogY ^ 2) = N3.frac (18547765974718188173449) (927988205759169228519561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082F02LogH1 = N3.frac (2919087897116280122131890563171235630160122973266986652154364773966076079338107060471335769136651) (8652002097061022637363201958882308379547470015828516963885939321258148573863676466991589495078145) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082F02LogH2 = N3.frac (1891720983743561189534410820083017047166234127827234701984826988039616864) (9323396615782402990108898200709268084544734761559759165488214305781813945) := rfl
  have hInt19 : (927988205759169228519561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9323396615782402990108898200709268084544734761559759165488214305781813945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8652002097061022637363201958882308379547470015828516963885939321258148573863676466991589495078145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18547765974718188173449 : Int) * (1891720983743561189534410820083017047166234127827234701984826988039616864 : Int) * (8652002097061022637363201958882308379547470015828516963885939321258148573863676466991589495078145 : Int) = (35087198095939243010823243543799503644299634657480997525718333546693221383548238140805937443936 : Int) * 927988205759169228519561 * 9323396615782402990108898200709268084544734761559759165488214305781813945 := rfl
  have hBridge23 : ((q11EdgeS000G002082F02LogY ^ 2) * q11EdgeS000G002082F02LogH2) = N3.frac (35087198095939243010823243543799503644299634657480997525718333546693221383548238140805937443936) (8652002097061022637363201958882308379547470015828516963885939321258148573863676466991589495078145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8652002097061022637363201958882308379547470015828516963885939321258148573863676466991589495078145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8652002097061022637363201958882308379547470015828516963885939321258148573863676466991589495078145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8652002097061022637363201958882308379547470015828516963885939321258148573863676466991589495078145 + (35087198095939243010823243543799503644299634657480997525718333546693221383548238140805937443936 : Int) * 3) * (8652002097061022637363201958882308379547470015828516963885939321258148573863676466991589495078145 : Int) = (2919087897116280122131890563171235630160122973266986652154364773966076079338107060471335769136651 : Int) * 3 * 8652002097061022637363201958882308379547470015828516963885939321258148573863676466991589495078145 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G002082F02LogY ^ 2) * q11EdgeS000G002082F02LogH2)) = N3.frac (2919087897116280122131890563171235630160122973266986652154364773966076079338107060471335769136651) (8652002097061022637363201958882308379547470015828516963885939321258148573863676466991589495078145) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8652002097061022637363201958882308379547470015828516963885939321258148573863676466991589495078145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8652002097061022637363201958882308379547470015828516963885939321258148573863676466991589495078145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2919087897116280122131890563171235630160122973266986652154364773966076079338107060471335769136651 : Int) * 8652002097061022637363201958882308379547470015828516963885939321258148573863676466991589495078145 = (2919087897116280122131890563171235630160122973266986652154364773966076079338107060471335769136651 : Int) * 8652002097061022637363201958882308379547470015828516963885939321258148573863676466991589495078145 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G002082F02LogY ^ 2) * q11EdgeS000G002082F02LogH2)) = q11EdgeS000G002082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082F02LogY ^ 2) 1 4 q11EdgeS000G002082F02LogH2 q11EdgeS000G002082F02LogH1 q11EdgeS000G002082F02LogH2_exact hBridge32
theorem q11EdgeS000G002082F02LogH0_exact : hsum (q11EdgeS000G002082F02LogY ^ 2) 0 6 = q11EdgeS000G002082F02LogH0 := by
  have hBridge1 : q11EdgeS000G002082F02LogY = N3.frac (-136190183107) (963321444669) := rfl
  have hInt2 : (963321444669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963321444669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927988205759169228519561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136190183107 : Int) * (-136190183107 : Int) * (927988205759169228519561 : Int) = (18547765974718188173449 : Int) * 963321444669 * 963321444669 := rfl
  have hBridge6 : (q11EdgeS000G002082F02LogY * q11EdgeS000G002082F02LogY) = N3.frac (18547765974718188173449) (927988205759169228519561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F02LogY ^ 2) = (q11EdgeS000G002082F02LogY * q11EdgeS000G002082F02LogY) := pow_two q11EdgeS000G002082F02LogY
  have hBridge8 : (q11EdgeS000G002082F02LogY ^ 2) = N3.frac (18547765974718188173449) (927988205759169228519561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082F02LogH0 = N3.frac (8083098461451572937462181672707499599496605267319320084242217469175415367223448431030549065807165215616897873903727073644) (8028955902276227929886484204924345128616547780597861870384308728225340173530998200525860057507382201617727368974356094345) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082F02LogH1 = N3.frac (2919087897116280122131890563171235630160122973266986652154364773966076079338107060471335769136651) (8652002097061022637363201958882308379547470015828516963885939321258148573863676466991589495078145) := rfl
  have hInt19 : (927988205759169228519561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8652002097061022637363201958882308379547470015828516963885939321258148573863676466991589495078145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8028955902276227929886484204924345128616547780597861870384308728225340173530998200525860057507382201617727368974356094345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18547765974718188173449 : Int) * (2919087897116280122131890563171235630160122973266986652154364773966076079338107060471335769136651 : Int) * (8028955902276227929886484204924345128616547780597861870384308728225340173530998200525860057507382201617727368974356094345 : Int) = (54142559175345007575697467783154470880057486721458213857908740950075193692450230504689008299783013999170504929370979299 : Int) * 927988205759169228519561 * 8652002097061022637363201958882308379547470015828516963885939321258148573863676466991589495078145 := rfl
  have hBridge23 : ((q11EdgeS000G002082F02LogY ^ 2) * q11EdgeS000G002082F02LogH1) = N3.frac (54142559175345007575697467783154470880057486721458213857908740950075193692450230504689008299783013999170504929370979299) (8028955902276227929886484204924345128616547780597861870384308728225340173530998200525860057507382201617727368974356094345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8028955902276227929886484204924345128616547780597861870384308728225340173530998200525860057507382201617727368974356094345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8028955902276227929886484204924345128616547780597861870384308728225340173530998200525860057507382201617727368974356094345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8028955902276227929886484204924345128616547780597861870384308728225340173530998200525860057507382201617727368974356094345 + (54142559175345007575697467783154470880057486721458213857908740950075193692450230504689008299783013999170504929370979299 : Int) * 1) * (8028955902276227929886484204924345128616547780597861870384308728225340173530998200525860057507382201617727368974356094345 : Int) = (8083098461451572937462181672707499599496605267319320084242217469175415367223448431030549065807165215616897873903727073644 : Int) * 1 * 8028955902276227929886484204924345128616547780597861870384308728225340173530998200525860057507382201617727368974356094345 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G002082F02LogY ^ 2) * q11EdgeS000G002082F02LogH1)) = N3.frac (8083098461451572937462181672707499599496605267319320084242217469175415367223448431030549065807165215616897873903727073644) (8028955902276227929886484204924345128616547780597861870384308728225340173530998200525860057507382201617727368974356094345) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8028955902276227929886484204924345128616547780597861870384308728225340173530998200525860057507382201617727368974356094345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8028955902276227929886484204924345128616547780597861870384308728225340173530998200525860057507382201617727368974356094345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8083098461451572937462181672707499599496605267319320084242217469175415367223448431030549065807165215616897873903727073644 : Int) * 8028955902276227929886484204924345128616547780597861870384308728225340173530998200525860057507382201617727368974356094345 = (8083098461451572937462181672707499599496605267319320084242217469175415367223448431030549065807165215616897873903727073644 : Int) * 8028955902276227929886484204924345128616547780597861870384308728225340173530998200525860057507382201617727368974356094345 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G002082F02LogY ^ 2) * q11EdgeS000G002082F02LogH1)) = q11EdgeS000G002082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082F02LogY ^ 2) 0 5 q11EdgeS000G002082F02LogH1 q11EdgeS000G002082F02LogH0 q11EdgeS000G002082F02LogH1_exact hBridge32
theorem q11EdgeS000G002082F02LogP0_exact : (q11EdgeS000G002082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G002082F02LogP0 := by
  have hBridge1 : q11EdgeS000G002082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G002082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G002082F02LogP1_exact : (q11EdgeS000G002082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G002082F02LogP1 := by
  have hBridge1 : q11EdgeS000G002082F02LogP1 = N3.frac (18547765974718188173449) (927988205759169228519561) := rfl
  have hBridge2 : q11EdgeS000G002082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G002082F02LogY = N3.frac (-136190183107) (963321444669) := rfl
  have hInt4 : (963321444669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963321444669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927988205759169228519561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136190183107 : Int) * (-136190183107 : Int) * (927988205759169228519561 : Int) = (18547765974718188173449 : Int) * 963321444669 * 963321444669 := rfl
  have hBridge8 : (q11EdgeS000G002082F02LogY * q11EdgeS000G002082F02LogY) = N3.frac (18547765974718188173449) (927988205759169228519561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082F02LogY ^ 2) = (q11EdgeS000G002082F02LogY * q11EdgeS000G002082F02LogY) := pow_two q11EdgeS000G002082F02LogY
  have hBridge10 : (q11EdgeS000G002082F02LogY ^ 2) = N3.frac (18547765974718188173449) (927988205759169228519561) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927988205759169228519561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (927988205759169228519561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (18547765974718188173449 : Int) * (927988205759169228519561 : Int) = (18547765974718188173449 : Int) * 1 * 927988205759169228519561 := rfl
  have hBridge15 : (q11EdgeS000G002082F02LogP0 * (q11EdgeS000G002082F02LogY ^ 2)) = N3.frac (18547765974718188173449) (927988205759169228519561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (927988205759169228519561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (927988205759169228519561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18547765974718188173449 : Int) * 927988205759169228519561 = (18547765974718188173449 : Int) * 927988205759169228519561 := rfl
  have hBridge19 : (q11EdgeS000G002082F02LogP0 * (q11EdgeS000G002082F02LogY ^ 2)) = q11EdgeS000G002082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082F02LogY ^ 2) 0 q11EdgeS000G002082F02LogP0 q11EdgeS000G002082F02LogP1 q11EdgeS000G002082F02LogP0_exact hBridge19
theorem q11EdgeS000G002082F02LogP2_exact : (q11EdgeS000G002082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G002082F02LogP2 := by
  have hBridge1 : q11EdgeS000G002082F02LogP2 = N3.frac (344019622652913741009368939101134010908555601) (861162110028122204906542357086995430807759632721) := rfl
  have hBridge2 : q11EdgeS000G002082F02LogP1 = N3.frac (18547765974718188173449) (927988205759169228519561) := rfl
  have hBridge3 : q11EdgeS000G002082F02LogY = N3.frac (-136190183107) (963321444669) := rfl
  have hInt4 : (963321444669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963321444669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927988205759169228519561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136190183107 : Int) * (-136190183107 : Int) * (927988205759169228519561 : Int) = (18547765974718188173449 : Int) * 963321444669 * 963321444669 := rfl
  have hBridge8 : (q11EdgeS000G002082F02LogY * q11EdgeS000G002082F02LogY) = N3.frac (18547765974718188173449) (927988205759169228519561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082F02LogY ^ 2) = (q11EdgeS000G002082F02LogY * q11EdgeS000G002082F02LogY) := pow_two q11EdgeS000G002082F02LogY
  have hBridge10 : (q11EdgeS000G002082F02LogY ^ 2) = N3.frac (18547765974718188173449) (927988205759169228519561) := hBridge9.trans hBridge8
  have hInt11 : (927988205759169228519561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927988205759169228519561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (861162110028122204906542357086995430807759632721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18547765974718188173449 : Int) * (18547765974718188173449 : Int) * (861162110028122204906542357086995430807759632721 : Int) = (344019622652913741009368939101134010908555601 : Int) * 927988205759169228519561 * 927988205759169228519561 := rfl
  have hBridge15 : (q11EdgeS000G002082F02LogP1 * (q11EdgeS000G002082F02LogY ^ 2)) = N3.frac (344019622652913741009368939101134010908555601) (861162110028122204906542357086995430807759632721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (861162110028122204906542357086995430807759632721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (861162110028122204906542357086995430807759632721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (344019622652913741009368939101134010908555601 : Int) * 861162110028122204906542357086995430807759632721 = (344019622652913741009368939101134010908555601 : Int) * 861162110028122204906542357086995430807759632721 := rfl
  have hBridge19 : (q11EdgeS000G002082F02LogP1 * (q11EdgeS000G002082F02LogY ^ 2)) = q11EdgeS000G002082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082F02LogY ^ 2) 1 q11EdgeS000G002082F02LogP1 q11EdgeS000G002082F02LogP2 q11EdgeS000G002082F02LogP1_exact hBridge19
theorem q11EdgeS000G002082F02LogP3_exact : (q11EdgeS000G002082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G002082F02LogP3 := by
  have hBridge1 : q11EdgeS000G002082F02LogP3 = N3.frac (6380795451677103921874331967225763676313050752893907162049048437849) (799148281352777399152191274346508692960977265276550785613275511924155481) := rfl
  have hBridge2 : q11EdgeS000G002082F02LogP2 = N3.frac (344019622652913741009368939101134010908555601) (861162110028122204906542357086995430807759632721) := rfl
  have hBridge3 : q11EdgeS000G002082F02LogY = N3.frac (-136190183107) (963321444669) := rfl
  have hInt4 : (963321444669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963321444669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927988205759169228519561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136190183107 : Int) * (-136190183107 : Int) * (927988205759169228519561 : Int) = (18547765974718188173449 : Int) * 963321444669 * 963321444669 := rfl
  have hBridge8 : (q11EdgeS000G002082F02LogY * q11EdgeS000G002082F02LogY) = N3.frac (18547765974718188173449) (927988205759169228519561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082F02LogY ^ 2) = (q11EdgeS000G002082F02LogY * q11EdgeS000G002082F02LogY) := pow_two q11EdgeS000G002082F02LogY
  have hBridge10 : (q11EdgeS000G002082F02LogY ^ 2) = N3.frac (18547765974718188173449) (927988205759169228519561) := hBridge9.trans hBridge8
  have hInt11 : (861162110028122204906542357086995430807759632721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927988205759169228519561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (799148281352777399152191274346508692960977265276550785613275511924155481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (344019622652913741009368939101134010908555601 : Int) * (18547765974718188173449 : Int) * (799148281352777399152191274346508692960977265276550785613275511924155481 : Int) = (6380795451677103921874331967225763676313050752893907162049048437849 : Int) * 861162110028122204906542357086995430807759632721 * 927988205759169228519561 := rfl
  have hBridge15 : (q11EdgeS000G002082F02LogP2 * (q11EdgeS000G002082F02LogY ^ 2)) = N3.frac (6380795451677103921874331967225763676313050752893907162049048437849) (799148281352777399152191274346508692960977265276550785613275511924155481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (799148281352777399152191274346508692960977265276550785613275511924155481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (799148281352777399152191274346508692960977265276550785613275511924155481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6380795451677103921874331967225763676313050752893907162049048437849 : Int) * 799148281352777399152191274346508692960977265276550785613275511924155481 = (6380795451677103921874331967225763676313050752893907162049048437849 : Int) * 799148281352777399152191274346508692960977265276550785613275511924155481 := rfl
  have hBridge19 : (q11EdgeS000G002082F02LogP2 * (q11EdgeS000G002082F02LogY ^ 2)) = q11EdgeS000G002082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082F02LogY ^ 2) 2 q11EdgeS000G002082F02LogP2 q11EdgeS000G002082F02LogP3 q11EdgeS000G002082F02LogP2_exact hBridge19
theorem q11EdgeS000G002082F02LogP4_exact : (q11EdgeS000G002082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G002082F02LogP4 := by
  have hBridge1 : q11EdgeS000G002082F02LogP4 = N3.frac (118349500770253161187594354975075583563743294673166094479109954170206521299653300108471201) (741600179748087654631131596475626432532640287071015739761651941822127020616886554313564813863841) := rfl
  have hBridge2 : q11EdgeS000G002082F02LogP3 = N3.frac (6380795451677103921874331967225763676313050752893907162049048437849) (799148281352777399152191274346508692960977265276550785613275511924155481) := rfl
  have hBridge3 : q11EdgeS000G002082F02LogY = N3.frac (-136190183107) (963321444669) := rfl
  have hInt4 : (963321444669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963321444669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927988205759169228519561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136190183107 : Int) * (-136190183107 : Int) * (927988205759169228519561 : Int) = (18547765974718188173449 : Int) * 963321444669 * 963321444669 := rfl
  have hBridge8 : (q11EdgeS000G002082F02LogY * q11EdgeS000G002082F02LogY) = N3.frac (18547765974718188173449) (927988205759169228519561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082F02LogY ^ 2) = (q11EdgeS000G002082F02LogY * q11EdgeS000G002082F02LogY) := pow_two q11EdgeS000G002082F02LogY
  have hBridge10 : (q11EdgeS000G002082F02LogY ^ 2) = N3.frac (18547765974718188173449) (927988205759169228519561) := hBridge9.trans hBridge8
  have hInt11 : (799148281352777399152191274346508692960977265276550785613275511924155481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927988205759169228519561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (741600179748087654631131596475626432532640287071015739761651941822127020616886554313564813863841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6380795451677103921874331967225763676313050752893907162049048437849 : Int) * (18547765974718188173449 : Int) * (741600179748087654631131596475626432532640287071015739761651941822127020616886554313564813863841 : Int) = (118349500770253161187594354975075583563743294673166094479109954170206521299653300108471201 : Int) * 799148281352777399152191274346508692960977265276550785613275511924155481 * 927988205759169228519561 := rfl
  have hBridge15 : (q11EdgeS000G002082F02LogP3 * (q11EdgeS000G002082F02LogY ^ 2)) = N3.frac (118349500770253161187594354975075583563743294673166094479109954170206521299653300108471201) (741600179748087654631131596475626432532640287071015739761651941822127020616886554313564813863841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (741600179748087654631131596475626432532640287071015739761651941822127020616886554313564813863841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (741600179748087654631131596475626432532640287071015739761651941822127020616886554313564813863841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (118349500770253161187594354975075583563743294673166094479109954170206521299653300108471201 : Int) * 741600179748087654631131596475626432532640287071015739761651941822127020616886554313564813863841 = (118349500770253161187594354975075583563743294673166094479109954170206521299653300108471201 : Int) * 741600179748087654631131596475626432532640287071015739761651941822127020616886554313564813863841 := rfl
  have hBridge19 : (q11EdgeS000G002082F02LogP3 * (q11EdgeS000G002082F02LogY ^ 2)) = q11EdgeS000G002082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082F02LogY ^ 2) 3 q11EdgeS000G002082F02LogP3 q11EdgeS000G002082F02LogP4 q11EdgeS000G002082F02LogP3_exact hBridge19
theorem q11EdgeS000G002082F02LogP5_exact : (q11EdgeS000G002082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G002082F02LogP5 := by
  have hBridge1 : q11EdgeS000G002082F02LogP5 = N3.frac (2195118843511385586227989144547821096339684400289968100892547390590604861387350459736018968268582739418009342249) (688196220195105251133127217564943868167132666908388160318655033847886300588371274330788004929204188710090917340659093801) := rfl
  have hBridge2 : q11EdgeS000G002082F02LogP4 = N3.frac (118349500770253161187594354975075583563743294673166094479109954170206521299653300108471201) (741600179748087654631131596475626432532640287071015739761651941822127020616886554313564813863841) := rfl
  have hBridge3 : q11EdgeS000G002082F02LogY = N3.frac (-136190183107) (963321444669) := rfl
  have hInt4 : (963321444669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963321444669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927988205759169228519561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136190183107 : Int) * (-136190183107 : Int) * (927988205759169228519561 : Int) = (18547765974718188173449 : Int) * 963321444669 * 963321444669 := rfl
  have hBridge8 : (q11EdgeS000G002082F02LogY * q11EdgeS000G002082F02LogY) = N3.frac (18547765974718188173449) (927988205759169228519561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082F02LogY ^ 2) = (q11EdgeS000G002082F02LogY * q11EdgeS000G002082F02LogY) := pow_two q11EdgeS000G002082F02LogY
  have hBridge10 : (q11EdgeS000G002082F02LogY ^ 2) = N3.frac (18547765974718188173449) (927988205759169228519561) := hBridge9.trans hBridge8
  have hInt11 : (741600179748087654631131596475626432532640287071015739761651941822127020616886554313564813863841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927988205759169228519561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (688196220195105251133127217564943868167132666908388160318655033847886300588371274330788004929204188710090917340659093801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (118349500770253161187594354975075583563743294673166094479109954170206521299653300108471201 : Int) * (18547765974718188173449 : Int) * (688196220195105251133127217564943868167132666908388160318655033847886300588371274330788004929204188710090917340659093801 : Int) = (2195118843511385586227989144547821096339684400289968100892547390590604861387350459736018968268582739418009342249 : Int) * 741600179748087654631131596475626432532640287071015739761651941822127020616886554313564813863841 * 927988205759169228519561 := rfl
  have hBridge15 : (q11EdgeS000G002082F02LogP4 * (q11EdgeS000G002082F02LogY ^ 2)) = N3.frac (2195118843511385586227989144547821096339684400289968100892547390590604861387350459736018968268582739418009342249) (688196220195105251133127217564943868167132666908388160318655033847886300588371274330788004929204188710090917340659093801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (688196220195105251133127217564943868167132666908388160318655033847886300588371274330788004929204188710090917340659093801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (688196220195105251133127217564943868167132666908388160318655033847886300588371274330788004929204188710090917340659093801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2195118843511385586227989144547821096339684400289968100892547390590604861387350459736018968268582739418009342249 : Int) * 688196220195105251133127217564943868167132666908388160318655033847886300588371274330788004929204188710090917340659093801 = (2195118843511385586227989144547821096339684400289968100892547390590604861387350459736018968268582739418009342249 : Int) * 688196220195105251133127217564943868167132666908388160318655033847886300588371274330788004929204188710090917340659093801 := rfl
  have hBridge19 : (q11EdgeS000G002082F02LogP4 * (q11EdgeS000G002082F02LogY ^ 2)) = q11EdgeS000G002082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082F02LogY ^ 2) 4 q11EdgeS000G002082F02LogP4 q11EdgeS000G002082F02LogP5 q11EdgeS000G002082F02LogP4_exact hBridge19
theorem q11EdgeS000G002082F02LogP6_exact : (q11EdgeS000G002082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G002082F02LogP6 := by
  have hBridge1 : q11EdgeS000G002082F02LogP6 = N3.frac (40714550596143216650558463341293669359931573935809892674377560677717402569184222965844870696622046508916693168654671698331427215746801) (638637975589097865340700921907008125514719270106213711136566714819756888135027543030281957260858661155901220996189900991040141561514935062341361) := rfl
  have hBridge2 : q11EdgeS000G002082F02LogP5 = N3.frac (2195118843511385586227989144547821096339684400289968100892547390590604861387350459736018968268582739418009342249) (688196220195105251133127217564943868167132666908388160318655033847886300588371274330788004929204188710090917340659093801) := rfl
  have hBridge3 : q11EdgeS000G002082F02LogY = N3.frac (-136190183107) (963321444669) := rfl
  have hInt4 : (963321444669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963321444669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927988205759169228519561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136190183107 : Int) * (-136190183107 : Int) * (927988205759169228519561 : Int) = (18547765974718188173449 : Int) * 963321444669 * 963321444669 := rfl
  have hBridge8 : (q11EdgeS000G002082F02LogY * q11EdgeS000G002082F02LogY) = N3.frac (18547765974718188173449) (927988205759169228519561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082F02LogY ^ 2) = (q11EdgeS000G002082F02LogY * q11EdgeS000G002082F02LogY) := pow_two q11EdgeS000G002082F02LogY
  have hBridge10 : (q11EdgeS000G002082F02LogY ^ 2) = N3.frac (18547765974718188173449) (927988205759169228519561) := hBridge9.trans hBridge8
  have hInt11 : (688196220195105251133127217564943868167132666908388160318655033847886300588371274330788004929204188710090917340659093801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927988205759169228519561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (638637975589097865340700921907008125514719270106213711136566714819756888135027543030281957260858661155901220996189900991040141561514935062341361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2195118843511385586227989144547821096339684400289968100892547390590604861387350459736018968268582739418009342249 : Int) * (18547765974718188173449 : Int) * (638637975589097865340700921907008125514719270106213711136566714819756888135027543030281957260858661155901220996189900991040141561514935062341361 : Int) = (40714550596143216650558463341293669359931573935809892674377560677717402569184222965844870696622046508916693168654671698331427215746801 : Int) * 688196220195105251133127217564943868167132666908388160318655033847886300588371274330788004929204188710090917340659093801 * 927988205759169228519561 := rfl
  have hBridge15 : (q11EdgeS000G002082F02LogP5 * (q11EdgeS000G002082F02LogY ^ 2)) = N3.frac (40714550596143216650558463341293669359931573935809892674377560677717402569184222965844870696622046508916693168654671698331427215746801) (638637975589097865340700921907008125514719270106213711136566714819756888135027543030281957260858661155901220996189900991040141561514935062341361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (638637975589097865340700921907008125514719270106213711136566714819756888135027543030281957260858661155901220996189900991040141561514935062341361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (638637975589097865340700921907008125514719270106213711136566714819756888135027543030281957260858661155901220996189900991040141561514935062341361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40714550596143216650558463341293669359931573935809892674377560677717402569184222965844870696622046508916693168654671698331427215746801 : Int) * 638637975589097865340700921907008125514719270106213711136566714819756888135027543030281957260858661155901220996189900991040141561514935062341361 = (40714550596143216650558463341293669359931573935809892674377560677717402569184222965844870696622046508916693168654671698331427215746801 : Int) * 638637975589097865340700921907008125514719270106213711136566714819756888135027543030281957260858661155901220996189900991040141561514935062341361 := rfl
  have hBridge19 : (q11EdgeS000G002082F02LogP5 * (q11EdgeS000G002082F02LogY ^ 2)) = q11EdgeS000G002082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082F02LogY ^ 2) 5 q11EdgeS000G002082F02LogP5 q11EdgeS000G002082F02LogP6 q11EdgeS000G002082F02LogP5_exact hBridge19
def q11EdgeS000G002082F02LogPositive : QI := ⟨((437204020225 : Rat) / 137438953472), ((1748816080921 : Rat) / 549755813888)⟩
theorem q11EdgeS000G002082F02LogPositive_exact : logPos q11EdgeS000G002082F02LogArgument q11EdgeS000G002082F02LogK = q11EdgeS000G002082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G002082F02LogArgument q11EdgeS000G002082F02LogK q11EdgeS000G002082F02LogDown q11EdgeS000G002082F02LogUp q11EdgeS000G002082F02LogY q11EdgeS000G002082F02LogH0 q11EdgeS000G002082F02LogP6 q11EdgeS000G002082F02LogPositive
    q11EdgeS000G002082F02LogDown_exact q11EdgeS000G002082F02LogUp_exact q11EdgeS000G002082F02LogY_exact q11EdgeS000G002082F02LogH0_exact q11EdgeS000G002082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082F02LogDown = N3.frac (413565630781) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G002082F02LogUp = N3.frac (827131261563) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G002082F02LogY = N3.frac (-136190183107) (963321444669) := rfl
  have hBridge7 : q11EdgeS000G002082F02LogH0 = N3.frac (8083098461451572937462181672707499599496605267319320084242217469175415367223448431030549065807165215616897873903727073644) (8028955902276227929886484204924345128616547780597861870384308728225340173530998200525860057507382201617727368974356094345) := rfl
  have hBridge8 : q11EdgeS000G002082F02LogP6 = N3.frac (40714550596143216650558463341293669359931573935809892674377560677717402569184222965844870696622046508916693168654671698331427215746801) (638637975589097865340700921907008125514719270106213711136566714819756888135027543030281957260858661155901220996189900991040141561514935062341361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (413565630781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 413565630780 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G002082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (963321444669 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 963321444668 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-136190183107 : Int) * 1 < (0 : Int) * 963321444669 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136190183106 rfl
  have hBridge16 : q11EdgeS000G002082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G002082F02LogY) = N3.frac (136190183107) (963321444669) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-136190183107) (963321444669))
  have hInt18 : (963321444669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8028955902276227929886484204924345128616547780597861870384308728225340173530998200525860057507382201617727368974356094345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7734465398964430274914175205464969993147645421344997945511122710302940792539844341384210866091734841594726957960957121618469861296805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-136190183107 : Int) * (8083098461451572937462181672707499599496605267319320084242217469175415367223448431030549065807165215616897873903727073644 : Int) * (7734465398964430274914175205464969993147645421344997945511122710302940792539844341384210866091734841594726957960957121618469861296805 : Int) = (-1100838659536999699366140381893733914907571836381118885311690262466713947164943088006022337983025623467466457410267587049329633731908 : Int) * 963321444669 * 8028955902276227929886484204924345128616547780597861870384308728225340173530998200525860057507382201617727368974356094345 := rfl
  have hBridge22 : (q11EdgeS000G002082F02LogY * q11EdgeS000G002082F02LogH0) = N3.frac (-1100838659536999699366140381893733914907571836381118885311690262466713947164943088006022337983025623467466457410267587049329633731908) (7734465398964430274914175205464969993147645421344997945511122710302940792539844341384210866091734841594726957960957121618469861296805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7734465398964430274914175205464969993147645421344997945511122710302940792539844341384210866091734841594726957960957121618469861296805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7734465398964430274914175205464969993147645421344997945511122710302940792539844341384210866091734841594726957960957121618469861296805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1100838659536999699366140381893733914907571836381118885311690262466713947164943088006022337983025623467466457410267587049329633731908 : Int) * (7734465398964430274914175205464969993147645421344997945511122710302940792539844341384210866091734841594726957960957121618469861296805 : Int) = (-2201677319073999398732280763787467829815143672762237770623380524933427894329886176012044675966051246934932914820535174098659267463816 : Int) * 1 * 7734465398964430274914175205464969993147645421344997945511122710302940792539844341384210866091734841594726957960957121618469861296805 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G002082F02LogY * q11EdgeS000G002082F02LogH0)) = N3.frac (-2201677319073999398732280763787467829815143672762237770623380524933427894329886176012044675966051246934932914820535174098659267463816) (7734465398964430274914175205464969993147645421344997945511122710302940792539844341384210866091734841594726957960957121618469861296805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (963321444669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (638637975589097865340700921907008125514719270106213711136566714819756888135027543030281957260858661155901220996189900991040141561514935062341361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (615213657264975311966428035976519217946361046502691017285733301672867537421598557894036777082935279552123917644710690767356863994008836776474401456151654509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (136190183107 : Int) * (40714550596143216650558463341293669359931573935809892674377560677717402569184222965844870696622046508916693168654671698331427215746801 : Int) * (615213657264975311966428035976519217946361046502691017285733301672867537421598557894036777082935279552123917644710690767356863994008836776474401456151654509 : Int) = (5544922100807960683635528356259331864388996543308657947665497915950336070697631561333927547129695160422434550848015771446727738885200021939490707 : Int) * 963321444669 * 638637975589097865340700921907008125514719270106213711136566714819756888135027543030281957260858661155901220996189900991040141561514935062341361 := rfl
  have hBridge32 : ((-q11EdgeS000G002082F02LogY) * q11EdgeS000G002082F02LogP6) = N3.frac (5544922100807960683635528356259331864388996543308657947665497915950336070697631561333927547129695160422434550848015771446727738885200021939490707) (615213657264975311966428035976519217946361046502691017285733301672867537421598557894036777082935279552123917644710690767356863994008836776474401456151654509) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (963321444669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (963321444669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (927988205759169228519561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-136190183107 : Int) * (-136190183107 : Int) * (927988205759169228519561 : Int) = (18547765974718188173449 : Int) * 963321444669 * 963321444669 := rfl
  have hBridge37 : (q11EdgeS000G002082F02LogY * q11EdgeS000G002082F02LogY) = N3.frac (18547765974718188173449) (927988205759169228519561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G002082F02LogY ^ 2) = (q11EdgeS000G002082F02LogY * q11EdgeS000G002082F02LogY) := pow_two q11EdgeS000G002082F02LogY
  have hBridge39 : (q11EdgeS000G002082F02LogY ^ 2) = N3.frac (18547765974718188173449) (927988205759169228519561) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (927988205759169228519561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (927988205759169228519561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 927988205759169228519561 - (18547765974718188173449 : Int) * 1) * (927988205759169228519561 : Int) = (909440439784451040346112 : Int) * 1 * 927988205759169228519561 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G002082F02LogY ^ 2)) = N3.frac (909440439784451040346112) (927988205759169228519561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (615213657264975311966428035976519217946361046502691017285733301672867537421598557894036777082935279552123917644710690767356863994008836776474401456151654509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (927988205759169228519561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (602917338337014089429270719415251290143170804046716278909717703394348551537710024522411357972989777724140405820952177690921787270471434772394966133745123328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (909440439784451040346112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (5544922100807960683635528356259331864388996543308657947665497915950336070697631561333927547129695160422434550848015771446727738885200021939490707 : Int) * 927988205759169228519561 * (602917338337014089429270719415251290143170804046716278909717703394348551537710024522411357972989777724140405820952177690921787270471434772394966133745123328 : Int) = (5544922100807960683635528356259331864388996543308657947665497915950336070697631561333927547129695160422434550848015771446727738885200021939490707 : Int) * 615213657264975311966428035976519217946361046502691017285733301672867537421598557894036777082935279552123917644710690767356863994008836776474401456151654509 * (909440439784451040346112 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G002082F02LogY) * q11EdgeS000G002082F02LogP6) / ((1 : Rat) - (q11EdgeS000G002082F02LogY ^ 2))) = N3.frac (5544922100807960683635528356259331864388996543308657947665497915950336070697631561333927547129695160422434550848015771446727738885200021939490707) (602917338337014089429270719415251290143170804046716278909717703394348551537710024522411357972989777724140405820952177690921787270471434772394966133745123328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (602917338337014089429270719415251290143170804046716278909717703394348551537710024522411357972989777724140405820952177690921787270471434772394966133745123328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (301458669168507044714635359707625645071585402023358139454858851697174275768855012261205678986494888862070202910476088845460893635235717386197483066872561664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (5544922100807960683635528356259331864388996543308657947665497915950336070697631561333927547129695160422434550848015771446727738885200021939490707 : Int) * (301458669168507044714635359707625645071585402023358139454858851697174275768855012261205678986494888862070202910476088845460893635235717386197483066872561664 : Int) = (5544922100807960683635528356259331864388996543308657947665497915950336070697631561333927547129695160422434550848015771446727738885200021939490707 : Int) * 1 * 602917338337014089429270719415251290143170804046716278909717703394348551537710024522411357972989777724140405820952177690921787270471434772394966133745123328 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G002082F02LogY) * q11EdgeS000G002082F02LogP6) / ((1 : Rat) - (q11EdgeS000G002082F02LogY ^ 2)))) = N3.frac (5544922100807960683635528356259331864388996543308657947665497915950336070697631561333927547129695160422434550848015771446727738885200021939490707) (301458669168507044714635359707625645071585402023358139454858851697174275768855012261205678986494888862070202910476088845460893635235717386197483066872561664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS000G002082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G002082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G002082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G002082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((827131261563 : Int) * 549755813888 - (413565630781 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G002082F02LogUp - q11EdgeS000G002082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (827131261562 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (413565630781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (827131261562 : Int) = (1 : Int) * 1099511627776 * (413565630781 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G002082F02LogUp - q11EdgeS000G002082F02LogDown) / q11EdgeS000G002082F02LogDown) = N3.frac (1) (827131261562) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (7734465398964430274914175205464969993147645421344997945511122710302940792539844341384210866091734841594726957960957121618469861296805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (301458669168507044714635359707625645071585402023358139454858851697174275768855012261205678986494888862070202910476088845460893635235717386197483066872561664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (10551053420897746565012237589766897577505489070817534880920059809401099651909925429142198764527321110172457101866663109591131277233250108516911907340539658240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2201677319073999398732280763787467829815143672762237770623380524933427894329886176012044675966051246934932914820535174098659267463816 : Int) * 301458669168507044714635359707625645071585402023358139454858851697174275768855012261205678986494888862070202910476088845460893635235717386197483066872561664 - (5544922100807960683635528356259331864388996543308657947665497915950336070697631561333927547129695160422434550848015771446727738885200021939490707 : Int) * 7734465398964430274914175205464969993147645421344997945511122710302940792539844341384210866091734841594726957960957121618469861296805) * (10551053420897746565012237589766897577505489070817534880920059809401099651909925429142198764527321110172457101866663109591131277233250108516911907340539658240 : Int) = (-3003441584177235998712567224193817171165919897832618461164069908697367002598247088649826737568820650922912590708741181511035319810161423061713670691496599833 : Int) * 7734465398964430274914175205464969993147645421344997945511122710302940792539844341384210866091734841594726957960957121618469861296805 * 301458669168507044714635359707625645071585402023358139454858851697174275768855012261205678986494888862070202910476088845460893635235717386197483066872561664 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G002082F02LogY * q11EdgeS000G002082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G002082F02LogY) * q11EdgeS000G002082F02LogP6) / ((1 : Rat) - (q11EdgeS000G002082F02LogY ^ 2))))) = N3.frac (-3003441584177235998712567224193817171165919897832618461164069908697367002598247088649826737568820650922912590708741181511035319810161423061713670691496599833) (10551053420897746565012237589766897577505489070817534880920059809401099651909925429142198764527321110172457101866663109591131277233250108516911907340539658240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G002082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (10551053420897746565012237589766897577505489070817534880920059809401099651909925429142198764527321110172457101866663109591131277233250108516911907340539658240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (201245373170809680271382095141733123350248128334379861467744060695669167555044659216732001581713125422906057393391859237501740975060465021455991885004800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3003441584177235998712567224193817171165919897832618461164069908697367002598247088649826737568820650922912590708741181511035319810161423061713670691496599833 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 10551053420897746565012237589766897577505489070817534880920059809401099651909925429142198764527321110172457101866663109591131277233250108516911907340539658240) * (201245373170809680271382095141733123350248128334379861467744060695669167555044659216732001581713125422906057393391859237501740975060465021455991885004800000000000000000000 : Int) = (640177213077277352580098222757528759246551607258980724506702201330586381122392825845622418837762596738900316092847296930008344367914067624119508403517542720198619434447883 : Int) * 10551053420897746565012237589766897577505489070817534880920059809401099651909925429142198764527321110172457101866663109591131277233250108516911907340539658240 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G002082F02LogY * q11EdgeS000G002082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G002082F02LogY) * q11EdgeS000G002082F02LogP6) / ((1 : Rat) - (q11EdgeS000G002082F02LogY ^ 2))))) + ((q11EdgeS000G002082F02LogK : Rat) * L2.lo)) = N3.frac (640177213077277352580098222757528759246551607258980724506702201330586381122392825845622418837762596738900316092847296930008344367914067624119508403517542720198619434447883) (201245373170809680271382095141733123350248128334379861467744060695669167555044659216732001581713125422906057393391859237501740975060465021455991885004800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (7734465398964430274914175205464969993147645421344997945511122710302940792539844341384210866091734841594726957960957121618469861296805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (301458669168507044714635359707625645071585402023358139454858851697174275768855012261205678986494888862070202910476088845460893635235717386197483066872561664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (10551053420897746565012237589766897577505489070817534880920059809401099651909925429142198764527321110172457101866663109591131277233250108516911907340539658240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2201677319073999398732280763787467829815143672762237770623380524933427894329886176012044675966051246934932914820535174098659267463816 : Int) * 301458669168507044714635359707625645071585402023358139454858851697174275768855012261205678986494888862070202910476088845460893635235717386197483066872561664 + (5544922100807960683635528356259331864388996543308657947665497915950336070697631561333927547129695160422434550848015771446727738885200021939490707 : Int) * 7734465398964430274914175205464969993147645421344997945511122710302940792539844341384210866091734841594726957960957121618469861296805) * (10551053420897746565012237589766897577505489070817534880920059809401099651909925429142198764527321110172457101866663109591131277233250108516911907340539658240 : Int) = (-3003441583789091451656009976339330186227766667325388703132463852360782148481723563700992528275445722623833929479170762951674215808890481339749669155732250343 : Int) * 7734465398964430274914175205464969993147645421344997945511122710302940792539844341384210866091734841594726957960957121618469861296805 * 301458669168507044714635359707625645071585402023358139454858851697174275768855012261205678986494888862070202910476088845460893635235717386197483066872561664 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G002082F02LogY * q11EdgeS000G002082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G002082F02LogY) * q11EdgeS000G002082F02LogP6) / ((1 : Rat) - (q11EdgeS000G002082F02LogY ^ 2))))) = N3.frac (-3003441583789091451656009976339330186227766667325388703132463852360782148481723563700992528275445722623833929479170762951674215808890481339749669155732250343) (10551053420897746565012237589766897577505489070817534880920059809401099651909925429142198764527321110172457101866663109591131277233250108516911907340539658240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (10551053420897746565012237589766897577505489070817534880920059809401099651909925429142198764527321110172457101866663109591131277233250108516911907340539658240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (827131261562 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (10551053420897746565012237589766897577505489070817534880920059809401099651909925429142198764527321110172457101866663109591131277233250108516911907340539658240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-3003441583789091451656009976339330186227766667325388703132463852360782148481723563700992528275445722623833929479170762951674215808890481339749669155732250343 : Int) * 827131261562 + (1 : Int) * 10551053420897746565012237589766897577505489070817534880920059809401099651909925429142198764527321110172457101866663109591131277233250108516911907340539658240) * (10551053420897746565012237589766897577505489070817534880920059809401099651909925429142198764527321110172457101866663109591131277233250108516911907340539658240 : Int) = (-3003441583776335249694821181344887176289480794713219558357776784261265683056445862725664674621746198128231304270638375327805334778921986244518398644005166823 : Int) * 10551053420897746565012237589766897577505489070817534880920059809401099651909925429142198764527321110172457101866663109591131277233250108516911907340539658240 * 827131261562 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G002082F02LogY * q11EdgeS000G002082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G002082F02LogY) * q11EdgeS000G002082F02LogP6) / ((1 : Rat) - (q11EdgeS000G002082F02LogY ^ 2))))) + ((q11EdgeS000G002082F02LogUp - q11EdgeS000G002082F02LogDown) / q11EdgeS000G002082F02LogDown)) = N3.frac (-3003441583776335249694821181344887176289480794713219558357776784261265683056445862725664674621746198128231304270638375327805334778921986244518398644005166823) (10551053420897746565012237589766897577505489070817534880920059809401099651909925429142198764527321110172457101866663109591131277233250108516911907340539658240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G002082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (10551053420897746565012237589766897577505489070817534880920059809401099651909925429142198764527321110172457101866663109591131277233250108516911907340539658240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (201245373170809680271382095141733123350248128334379861467744060695669167555044659216732001581713125422906057393391859237501740975060465021455991885004800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3003441583776335249694821181344887176289480794713219558357776784261265683056445862725664674621746198128231304270638375327805334778921986244518398644005166823 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 10551053420897746565012237589766897577505489070817534880920059809401099651909925429142198764527321110172457101866663109591131277233250108516911907340539658240) * (201245373170809680271382095141733123350248128334379861467744060695669167555044659216732001581713125422906057393391859237501740975060465021455991885004800000000000000000000 : Int) = (640177213084923927536429500794665194329969505266721382135597399576401448298189363721201634101255640255829795315349803409921908488026920719463115894699062868525198710279157 : Int) * 10551053420897746565012237589766897577505489070817534880920059809401099651909925429142198764527321110172457101866663109591131277233250108516911907340539658240 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G002082F02LogY * q11EdgeS000G002082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G002082F02LogY) * q11EdgeS000G002082F02LogP6) / ((1 : Rat) - (q11EdgeS000G002082F02LogY ^ 2))))) + ((q11EdgeS000G002082F02LogUp - q11EdgeS000G002082F02LogDown) / q11EdgeS000G002082F02LogDown)) + ((q11EdgeS000G002082F02LogK : Rat) * L2.hi)) = N3.frac (640177213084923927536429500794665194329969505266721382135597399576401448298189363721201634101255640255829795315349803409921908488026920719463115894699062868525198710279157) (201245373170809680271382095141733123350248128334379861467744060695669167555044659216732001581713125422906057393391859237501740975060465021455991885004800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (201245373170809680271382095141733123350248128334379861467744060695669167555044659216732001581713125422906057393391859237501740975060465021455991885004800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3497632161800 : Int) * 201245373170809680271382095141733123350248128334379861467744060695669167555044659216732001581713125422906057393391859237501740975060465021455991885004800000000000000000000 ≤ (640177213077277352580098222757528759246551607258980724506702201330586381122392825845622418837762596738900316092847296930008344367914067624119508403517542720198619434447883 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33633349602702221701791816115149339530085869161772026571742591301981917862143996698500577883503048283418138730568339363584160376577323195888813080562968397740365167198208 rfl
  have hInt115 : (640177213077277352580098222757528759246551607258980724506702201330586381122392825845622418837762596738900316092847296930008344367914067624119508403517542720198619434447883 : Int) * 1099511627776 < ((3497632161800 : Int)+1) * 201245373170809680271382095141733123350248128334379861467744060695669167555044659216732001581713125422906057393391859237501740975060465021455991885004800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 167612023568107458569590279026583783820162259172607834896001469393687249692900662518231423698210077139487918662823519873917580598483141825567178804441831602259634832801791 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G002082F02LogY * q11EdgeS000G002082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G002082F02LogY) * q11EdgeS000G002082F02LogP6) / ((1 : Rat) - (q11EdgeS000G002082F02LogY ^ 2))))) + ((q11EdgeS000G002082F02LogK : Rat) * L2.lo))) = N3.frac (3497632161800) 1099511627776 := root129_rdn_cert (3497632161800 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (201245373170809680271382095141733123350248128334379861467744060695669167555044659216732001581713125422906057393391859237501740975060465021455991885004800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3497632161842 : Int)-1) * 201245373170809680271382095141733123350248128334379861467744060695669167555044659216732001581713125422906057393391859237501740975060465021455991885004800000000000000000000 < (640177213084923927536429500794665194329969505266721382135597399576401448298189363721201634101255640255829795315349803409921908488026920719463115894699062868525198710279157 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190071126746504962289445831670658666313190525055469662160580393106384557068652902008429537984800419277971573571252844113045068079908255981213929572064310412891736435064831 rfl
  have hInt119 : (640177213084923927536429500794665194329969505266721382135597399576401448298189363721201634101255640255829795315349803409921908488026920719463115894699062868525198710279157 : Int) * 1099511627776 ≤ (3497632161842 : Int) * 201245373170809680271382095141733123350248128334379861467744060695669167555044659216732001581713125422906057393391859237501740975060465021455991885004800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11174246424304717981936263471074457037057603278910199307163667589284610486391757208302463596912706144934483822139015124456672895152209040242062312940489587108263564935168 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G002082F02LogY * q11EdgeS000G002082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G002082F02LogY) * q11EdgeS000G002082F02LogP6) / ((1 : Rat) - (q11EdgeS000G002082F02LogY ^ 2))))) + ((q11EdgeS000G002082F02LogUp - q11EdgeS000G002082F02LogDown) / q11EdgeS000G002082F02LogDown)) + ((q11EdgeS000G002082F02LogK : Rat) * L2.hi))) = N3.frac (3497632161842) 1099511627776 := root129_rup_cert (3497632161842 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G002082F02LogPositive.lo = N3.frac (437204020225) (137438953472) := rfl
  have hBridge122 : q11EdgeS000G002082F02LogPositive.hi = N3.frac (1748816080921) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3497632161800 : Int) * 137438953472 = (437204020225 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G002082F02LogY * q11EdgeS000G002082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G002082F02LogY) * q11EdgeS000G002082F02LogP6) / ((1 : Rat) - (q11EdgeS000G002082F02LogY ^ 2))))) + ((q11EdgeS000G002082F02LogK : Rat) * L2.lo))) = q11EdgeS000G002082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3497632161842 : Int) * 549755813888 = (1748816080921 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G002082F02LogY * q11EdgeS000G002082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G002082F02LogY) * q11EdgeS000G002082F02LogP6) / ((1 : Rat) - (q11EdgeS000G002082F02LogY ^ 2))))) + ((q11EdgeS000G002082F02LogUp - q11EdgeS000G002082F02LogDown) / q11EdgeS000G002082F02LogDown)) + ((q11EdgeS000G002082F02LogK : Rat) * L2.hi))) = q11EdgeS000G002082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G002082F02LogValue : QI := ⟨((437204020225 : Rat) / 137438953472), ((1748816080921 : Rat) / 549755813888)⟩
theorem q11EdgeS000G002082F02LogValue_exact : logI q11EdgeS000G002082F02LogArgument = q11EdgeS000G002082F02LogValue := by
  refine q11LogI082_exact q11EdgeS000G002082F02LogArgument q11EdgeS000G002082F02LogK q11EdgeS000G002082F02LogPositive q11EdgeS000G002082F02LogValue q11EdgeS000G002082F02LogK_exact q11EdgeS000G002082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082F02LogArgument = N3.frac (37613851592901202936601518194470379462753641) (1562511489776998830916296564343866025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562511489776998830916296564343866025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562511489776998830916296564343866024999999 rfl
  have hInt7 : (0 : Int) * 1562511489776998830916296564343866025000000 < (37613851592901202936601518194470379462753641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37613851592901202936601518194470379462753640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G002082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G002082F02LogPositive.lo = N3.frac (437204020225) (137438953472) := rfl
  have hBridge10 : q11EdgeS000G002082F02LogPositive.hi = N3.frac (1748816080921) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G002082F02LogValue.lo = N3.frac (437204020225) (137438953472) := rfl
  have hBridge12 : q11EdgeS000G002082F02LogValue.hi = N3.frac (1748816080921) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (437204020225 : Int) * 137438953472 = (437204020225 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS000G002082F02LogPositive.lo = q11EdgeS000G002082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1748816080921 : Int) * 549755813888 = (1748816080921 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G002082F02LogPositive.hi = q11EdgeS000G002082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G002082F02AtanMagnitude : Rat := ((6133010799451343451629 : Rat) / 5488780775000000000)
def q11EdgeS000G002082F02AtanReduced : Rat := ((5488780775000000000 : Rat) / 6133010799451343451629)
def q11EdgeS000G002082F02AtanRatio : Rat := ((5488780775000000000 : Rat) / 6133010799451343451629)
def q11EdgeS000G002082F02AtanDown : Rat := ((984015597 : Rat) / 1099511627776)
def q11EdgeS000G002082F02AtanUp : Rat := ((492007799 : Rat) / 549755813888)
def q11EdgeS000G002082F02AtanIndex : Nat := 0
theorem q11EdgeS000G002082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G002082F02AtanArgument = q11EdgeS000G002082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G002082F02AtanArgument = N3.frac (6133010799451343451629) (5488780775000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5488780775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5488780774999999999 rfl
  have hInt5 : (0 : Int) * 5488780775000000000 ≤ (6133010799451343451629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6133010799451343451629 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G002082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G002082F02AtanMagnitude = N3.frac (6133010799451343451629) (5488780775000000000) := rfl
  have hInt8 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6133010799451343451629 : Int) * 5488780775000000000 = (6133010799451343451629 : Int) * 5488780775000000000 := rfl
  have hBridge11 : q11EdgeS000G002082F02AtanArgument = q11EdgeS000G002082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G002082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G002082F02AtanMagnitude = q11EdgeS000G002082F02AtanReduced := by
  have hBridge1 : q11EdgeS000G002082F02AtanMagnitude = N3.frac (6133010799451343451629) (5488780775000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5488780775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5488780774999999999 rfl
  have hInt5 : (1 : Int) * 5488780775000000000 < (6133010799451343451629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6127522018676343451628 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G002082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5488780775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6133010799451343451629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6133010799451343451629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5488780775000000000 * (6133010799451343451629 : Int) = (5488780775000000000 : Int) * 1 * (6133010799451343451629 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G002082F02AtanMagnitude) = N3.frac (5488780775000000000) (6133010799451343451629) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G002082F02AtanReduced = N3.frac (5488780775000000000) (6133010799451343451629) := rfl
  have hInt14 : (6133010799451343451629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6133010799451343451629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5488780775000000000 : Int) * 6133010799451343451629 = (5488780775000000000 : Int) * 6133010799451343451629 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G002082F02AtanMagnitude) = q11EdgeS000G002082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G002082F02AtanIndex_exact : atIdx q11EdgeS000G002082F02AtanReduced = q11EdgeS000G002082F02AtanIndex := by
  have hBridge1 : q11EdgeS000G002082F02AtanReduced = N3.frac (5488780775000000000) (6133010799451343451629) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (6133010799451343451629 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6133010799451343451628 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (5488780775000000000 : Int) * 8 < (1 : Int) * 6133010799451343451629 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6089100553251343451628 rfl
  have hBridge13 : q11EdgeS000G002082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G002082F02AtanIndex]
theorem q11EdgeS000G002082F02AtanRatio_exact : (q11EdgeS000G002082F02AtanReduced - (q11EdgeS000G002082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G002082F02AtanReduced * ((q11EdgeS000G002082F02AtanIndex : Rat) / 4)) = q11EdgeS000G002082F02AtanRatio := by
  have hBridge1 : q11EdgeS000G002082F02AtanReduced = N3.frac (5488780775000000000) (6133010799451343451629) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G002082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G002082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G002082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G002082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6133010799451343451629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6133010799451343451629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5488780775000000000 : Int) * 1 - (0 : Int) * 6133010799451343451629) * (6133010799451343451629 : Int) = (5488780775000000000 : Int) * 6133010799451343451629 * 1 := rfl
  have hBridge16 : (q11EdgeS000G002082F02AtanReduced - ((q11EdgeS000G002082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (5488780775000000000) (6133010799451343451629) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6133010799451343451629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5488780775000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6133010799451343451629 * 1 := rfl
  have hBridge22 : (q11EdgeS000G002082F02AtanReduced * ((q11EdgeS000G002082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G002082F02AtanReduced * ((q11EdgeS000G002082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6133010799451343451629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6133010799451343451629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5488780775000000000 : Int) * 1 * (6133010799451343451629 : Int) = (5488780775000000000 : Int) * 6133010799451343451629 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G002082F02AtanReduced - ((q11EdgeS000G002082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G002082F02AtanReduced * ((q11EdgeS000G002082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (5488780775000000000) (6133010799451343451629) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G002082F02AtanRatio = N3.frac (5488780775000000000) (6133010799451343451629) := rfl
  have hInt35 : (6133010799451343451629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (6133010799451343451629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (5488780775000000000 : Int) * 6133010799451343451629 = (5488780775000000000 : Int) * 6133010799451343451629 := rfl
  have hBridge38 : ((q11EdgeS000G002082F02AtanReduced - ((q11EdgeS000G002082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G002082F02AtanReduced * ((q11EdgeS000G002082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G002082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G002082F02AtanDown_exact : rdn q11EdgeS000G002082F02AtanRatio = q11EdgeS000G002082F02AtanDown := by
  have hBridge1 : q11EdgeS000G002082F02AtanRatio = N3.frac (5488780775000000000) (6133010799451343451629) := rfl
  have hInt2 : 0 < (6133010799451343451629 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (984015597 : Int) * 6133010799451343451629 ≤ (5488780775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1196303807393248942487 rfl
  have hInt4 : (5488780775000000000 : Int) * 1099511627776 < ((984015597 : Int)+1) * 6133010799451343451629 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4936706992058094509141 rfl
  have hBridge5 : (rdn q11EdgeS000G002082F02AtanRatio) = N3.frac (984015597) 1099511627776 := root129_rdn_cert (984015597 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G002082F02AtanDown = N3.frac (984015597) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (984015597 : Int) * 1099511627776 = (984015597 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G002082F02AtanRatio) = q11EdgeS000G002082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G002082F02AtanUp_exact : rup q11EdgeS000G002082F02AtanRatio = q11EdgeS000G002082F02AtanUp := by
  have hBridge1 : q11EdgeS000G002082F02AtanRatio = N3.frac (5488780775000000000) (6133010799451343451629) := rfl
  have hInt2 : 0 < (6133010799451343451629 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((984015598 : Int)-1) * 6133010799451343451629 < (5488780775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1196303807393248942486 rfl
  have hInt4 : (5488780775000000000 : Int) * 1099511627776 ≤ (984015598 : Int) * 6133010799451343451629 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4936706992058094509142 rfl
  have hBridge5 : (rup q11EdgeS000G002082F02AtanRatio) = N3.frac (984015598) 1099511627776 := root129_rup_cert (984015598 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G002082F02AtanUp = N3.frac (492007799) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (984015598 : Int) * 549755813888 = (492007799 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G002082F02AtanRatio) = q11EdgeS000G002082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G002082F02AtanH0 : Rat := ((994165937638449451719112169865221342224758188832125260697166490973814150165358611612950763438444544824073965283502878947397 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G002082F02AtanH1 : Rat := ((822354613631625782247280432953570470893243404697910137811685340626522643810530484808576832253712521 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G002082F02AtanH2 : Rat := ((136047146154591611053438158793254815025035633221257213312939390077472467957 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G002082F02AtanH3 : Rat := ((16076507995626210284694803091878096329517027544951 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G002082F02AtanH4 : Rat := ((13298175301180664668370255 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G002082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G002082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G002082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G002082F02AtanP1 : Rat := ((968286695139266409 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G002082F02AtanP2 : Rat := ((937579123983722646809651642675755281 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G002082F02AtanP3 : Rat := ((907845391393767313226548710660983528484689884347655929 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G002082F02AtanP4 : Rat := ((879054613730084762909774115997074648643213918635135962160288003799388961 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G002082F02AtanP5 : Rat := ((851176886775628176516834762171414673339085880274691836342963898123880972761093151992711049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G002082F02AtanP6 : Rat := ((824183254674902562033403868586787842895990045338189580244469665047789682196578652950019103918709116968853041 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G002082F02AtanH6_exact : hsum (-q11EdgeS000G002082F02AtanDown ^ 2) 6 0 = q11EdgeS000G002082F02AtanH6 := by
  have hBridge1 : q11EdgeS000G002082F02AtanDown = N3.frac (984015597) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (984015597 : Int) * (984015597 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (968286695139266409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G002082F02AtanDown * q11EdgeS000G002082F02AtanDown) = N3.frac (968286695139266409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F02AtanDown ^ 2) = (q11EdgeS000G002082F02AtanDown * q11EdgeS000G002082F02AtanDown) := pow_two q11EdgeS000G002082F02AtanDown
  have hBridge8 : (q11EdgeS000G002082F02AtanDown ^ 2) = N3.frac (968286695139266409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082F02AtanDown ^ 2)) = N3.frac (-968286695139266409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (968286695139266409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G002082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G002082F02AtanH5_exact : hsum (-q11EdgeS000G002082F02AtanDown ^ 2) 5 1 = q11EdgeS000G002082F02AtanH5 := by
  have hBridge1 : q11EdgeS000G002082F02AtanDown = N3.frac (984015597) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (984015597 : Int) * (984015597 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (968286695139266409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G002082F02AtanDown * q11EdgeS000G002082F02AtanDown) = N3.frac (968286695139266409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F02AtanDown ^ 2) = (q11EdgeS000G002082F02AtanDown * q11EdgeS000G002082F02AtanDown) := pow_two q11EdgeS000G002082F02AtanDown
  have hBridge8 : (q11EdgeS000G002082F02AtanDown ^ 2) = N3.frac (968286695139266409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082F02AtanDown ^ 2)) = N3.frac (-968286695139266409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (968286695139266409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-968286695139266409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G002082F02AtanDown ^ 2)) * q11EdgeS000G002082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G002082F02AtanDown ^ 2)) * q11EdgeS000G002082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G002082F02AtanDown ^ 2)) * q11EdgeS000G002082F02AtanH6)) = q11EdgeS000G002082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082F02AtanDown ^ 2) 5 0 q11EdgeS000G002082F02AtanH6 q11EdgeS000G002082F02AtanH5 q11EdgeS000G002082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_afd47cfe372fb8ce : q11EdgeS000G002082F02AtanH4 = N3.frac (13298175301180664668370255) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G002082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F02AtanH4_exact : hsum (-q11EdgeS000G002082F02AtanDown ^ 2) 4 2 = q11EdgeS000G002082F02AtanH4 := by
  have hBridge1 : q11EdgeS000G002082F02AtanDown = N3.frac (984015597) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (984015597 : Int) * (984015597 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (968286695139266409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G002082F02AtanDown * q11EdgeS000G002082F02AtanDown) = N3.frac (968286695139266409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F02AtanDown ^ 2) = (q11EdgeS000G002082F02AtanDown * q11EdgeS000G002082F02AtanDown) := pow_two q11EdgeS000G002082F02AtanDown
  have hBridge8 : (q11EdgeS000G002082F02AtanDown ^ 2) = N3.frac (968286695139266409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082F02AtanDown ^ 2)) = N3.frac (-968286695139266409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (968286695139266409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082F02AtanH4 = N3.frac (13298175301180664668370255) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_afd47cfe372fb8ce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-968286695139266409 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-968286695139266409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G002082F02AtanDown ^ 2)) * q11EdgeS000G002082F02AtanH5) = N3.frac (-968286695139266409) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-968286695139266409 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298175301180664668370255 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G002082F02AtanDown ^ 2)) * q11EdgeS000G002082F02AtanH5)) = N3.frac (13298175301180664668370255) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298175301180664668370255 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298175301180664668370255 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G002082F02AtanDown ^ 2)) * q11EdgeS000G002082F02AtanH5)) = q11EdgeS000G002082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082F02AtanDown ^ 2) 4 1 q11EdgeS000G002082F02AtanH5 q11EdgeS000G002082F02AtanH4 q11EdgeS000G002082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c5d8a36c28b773df : q11EdgeS000G002082F02AtanH3 = N3.frac (16076507995626210284694803091878096329517027544951) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G002082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F02AtanH3_exact : hsum (-q11EdgeS000G002082F02AtanDown ^ 2) 3 3 = q11EdgeS000G002082F02AtanH3 := by
  have hBridge1 : q11EdgeS000G002082F02AtanDown = N3.frac (984015597) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (984015597 : Int) * (984015597 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (968286695139266409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G002082F02AtanDown * q11EdgeS000G002082F02AtanDown) = N3.frac (968286695139266409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F02AtanDown ^ 2) = (q11EdgeS000G002082F02AtanDown * q11EdgeS000G002082F02AtanDown) := pow_two q11EdgeS000G002082F02AtanDown
  have hBridge8 : (q11EdgeS000G002082F02AtanDown ^ 2) = N3.frac (968286695139266409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082F02AtanDown ^ 2)) = N3.frac (-968286695139266409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (968286695139266409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082F02AtanH3 = N3.frac (16076507995626210284694803091878096329517027544951) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c5d8a36c28b773df
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082F02AtanH4 = N3.frac (13298175301180664668370255) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_afd47cfe372fb8ce
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-968286695139266409 : Int) * (13298175301180664668370255 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1430716245973649390009714430983814032918255 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082F02AtanDown ^ 2)) * q11EdgeS000G002082F02AtanH4) = N3.frac (-1430716245973649390009714430983814032918255) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1430716245973649390009714430983814032918255 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16076507995626210284694803091878096329517027544951 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G002082F02AtanDown ^ 2)) * q11EdgeS000G002082F02AtanH4)) = N3.frac (16076507995626210284694803091878096329517027544951) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16076507995626210284694803091878096329517027544951 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16076507995626210284694803091878096329517027544951 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G002082F02AtanDown ^ 2)) * q11EdgeS000G002082F02AtanH4)) = q11EdgeS000G002082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082F02AtanDown ^ 2) 3 2 q11EdgeS000G002082F02AtanH4 q11EdgeS000G002082F02AtanH3 q11EdgeS000G002082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bd9b3aa8db4ce40a : q11EdgeS000G002082F02AtanH2 = N3.frac (136047146154591611053438158793254815025035633221257213312939390077472467957) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G002082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F02AtanH2_exact : hsum (-q11EdgeS000G002082F02AtanDown ^ 2) 2 4 = q11EdgeS000G002082F02AtanH2 := by
  have hBridge1 : q11EdgeS000G002082F02AtanDown = N3.frac (984015597) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (984015597 : Int) * (984015597 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (968286695139266409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G002082F02AtanDown * q11EdgeS000G002082F02AtanDown) = N3.frac (968286695139266409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F02AtanDown ^ 2) = (q11EdgeS000G002082F02AtanDown * q11EdgeS000G002082F02AtanDown) := pow_two q11EdgeS000G002082F02AtanDown
  have hBridge8 : (q11EdgeS000G002082F02AtanDown ^ 2) = N3.frac (968286695139266409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082F02AtanDown ^ 2)) = N3.frac (-968286695139266409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (968286695139266409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082F02AtanH2 = N3.frac (136047146154591611053438158793254815025035633221257213312939390077472467957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bd9b3aa8db4ce40a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082F02AtanH3 = N3.frac (16076507995626210284694803091878096329517027544951) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c5d8a36c28b773df
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-968286695139266409 : Int) * (16076507995626210284694803091878096329517027544951 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-15566668796464895149752789982138736125367633089292484857484411850959 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082F02AtanDown ^ 2)) * q11EdgeS000G002082F02AtanH3) = N3.frac (-15566668796464895149752789982138736125367633089292484857484411850959) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-15566668796464895149752789982138736125367633089292484857484411850959 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136047146154591611053438158793254815025035633221257213312939390077472467957 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G002082F02AtanDown ^ 2)) * q11EdgeS000G002082F02AtanH3)) = N3.frac (136047146154591611053438158793254815025035633221257213312939390077472467957) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136047146154591611053438158793254815025035633221257213312939390077472467957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136047146154591611053438158793254815025035633221257213312939390077472467957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G002082F02AtanDown ^ 2)) * q11EdgeS000G002082F02AtanH3)) = q11EdgeS000G002082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082F02AtanDown ^ 2) 2 3 q11EdgeS000G002082F02AtanH3 q11EdgeS000G002082F02AtanH2 q11EdgeS000G002082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e335c075647ccfa1 : q11EdgeS000G002082F02AtanH1 = N3.frac (822354613631625782247280432953570470893243404697910137811685340626522643810530484808576832253712521) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G002082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F02AtanH1_exact : hsum (-q11EdgeS000G002082F02AtanDown ^ 2) 1 5 = q11EdgeS000G002082F02AtanH1 := by
  have hBridge1 : q11EdgeS000G002082F02AtanDown = N3.frac (984015597) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (984015597 : Int) * (984015597 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (968286695139266409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G002082F02AtanDown * q11EdgeS000G002082F02AtanDown) = N3.frac (968286695139266409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F02AtanDown ^ 2) = (q11EdgeS000G002082F02AtanDown * q11EdgeS000G002082F02AtanDown) := pow_two q11EdgeS000G002082F02AtanDown
  have hBridge8 : (q11EdgeS000G002082F02AtanDown ^ 2) = N3.frac (968286695139266409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082F02AtanDown ^ 2)) = N3.frac (-968286695139266409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (968286695139266409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082F02AtanH1 = N3.frac (822354613631625782247280432953570470893243404697910137811685340626522643810530484808576832253712521) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e335c075647ccfa1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082F02AtanH2 = N3.frac (136047146154591611053438158793254815025035633221257213312939390077472467957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bd9b3aa8db4ce40a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-968286695139266409 : Int) * (136047146154591611053438158793254815025035633221257213312939390077472467957 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-131732641533158267641307235697742932612136467059539308559461677316871672042316754523738956413 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082F02AtanDown ^ 2)) * q11EdgeS000G002082F02AtanH2) = N3.frac (-131732641533158267641307235697742932612136467059539308559461677316871672042316754523738956413) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-131732641533158267641307235697742932612136467059539308559461677316871672042316754523738956413 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822354613631625782247280432953570470893243404697910137811685340626522643810530484808576832253712521 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G002082F02AtanDown ^ 2)) * q11EdgeS000G002082F02AtanH2)) = N3.frac (822354613631625782247280432953570470893243404697910137811685340626522643810530484808576832253712521) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822354613631625782247280432953570470893243404697910137811685340626522643810530484808576832253712521 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822354613631625782247280432953570470893243404697910137811685340626522643810530484808576832253712521 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G002082F02AtanDown ^ 2)) * q11EdgeS000G002082F02AtanH2)) = q11EdgeS000G002082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082F02AtanDown ^ 2) 1 4 q11EdgeS000G002082F02AtanH2 q11EdgeS000G002082F02AtanH1 q11EdgeS000G002082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_edf9c9404adff185 : q11EdgeS000G002082F02AtanH0 = N3.frac (994165937638449451719112169865221342224758188832125260697166490973814150165358611612950763438444544824073965283502878947397) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G002082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F02AtanH0_exact : hsum (-q11EdgeS000G002082F02AtanDown ^ 2) 0 6 = q11EdgeS000G002082F02AtanH0 := by
  have hBridge1 : q11EdgeS000G002082F02AtanDown = N3.frac (984015597) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (984015597 : Int) * (984015597 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (968286695139266409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G002082F02AtanDown * q11EdgeS000G002082F02AtanDown) = N3.frac (968286695139266409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082F02AtanDown ^ 2) = (q11EdgeS000G002082F02AtanDown * q11EdgeS000G002082F02AtanDown) := pow_two q11EdgeS000G002082F02AtanDown
  have hBridge8 : (q11EdgeS000G002082F02AtanDown ^ 2) = N3.frac (968286695139266409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082F02AtanDown ^ 2)) = N3.frac (-968286695139266409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (968286695139266409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082F02AtanH0 = N3.frac (994165937638449451719112169865221342224758188832125260697166490973814150165358611612950763438444544824073965283502878947397) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_edf9c9404adff185
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082F02AtanH1 = N3.frac (822354613631625782247280432953570470893243404697910137811685340626522643810530484808576832253712521) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e335c075647ccfa1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-968286695139266409 : Int) * (822354613631625782247280432953570470893243404697910137811685340626522643810530484808576832253712521 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-265425010355298416711355938229392178541407125791742637361294335184311125248319462697574408520278748755926004906002363 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082F02AtanDown ^ 2)) * q11EdgeS000G002082F02AtanH1) = N3.frac (-265425010355298416711355938229392178541407125791742637361294335184311125248319462697574408520278748755926004906002363) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-265425010355298416711355938229392178541407125791742637361294335184311125248319462697574408520278748755926004906002363 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994165937638449451719112169865221342224758188832125260697166490973814150165358611612950763438444544824073965283502878947397 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G002082F02AtanDown ^ 2)) * q11EdgeS000G002082F02AtanH1)) = N3.frac (994165937638449451719112169865221342224758188832125260697166490973814150165358611612950763438444544824073965283502878947397) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994165937638449451719112169865221342224758188832125260697166490973814150165358611612950763438444544824073965283502878947397 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994165937638449451719112169865221342224758188832125260697166490973814150165358611612950763438444544824073965283502878947397 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G002082F02AtanDown ^ 2)) * q11EdgeS000G002082F02AtanH1)) = q11EdgeS000G002082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082F02AtanDown ^ 2) 0 5 q11EdgeS000G002082F02AtanH1 q11EdgeS000G002082F02AtanH0 q11EdgeS000G002082F02AtanH1_exact hBridge33
theorem q11EdgeS000G002082F02AtanP0_exact : (q11EdgeS000G002082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G002082F02AtanP0 := by
  have hBridge1 : q11EdgeS000G002082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G002082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9a814eb0d763bc50 : q11EdgeS000G002082F02AtanP1 = N3.frac (968286695139266409) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G002082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F02AtanP1_exact : (q11EdgeS000G002082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G002082F02AtanP1 := by
  have hBridge1 : q11EdgeS000G002082F02AtanP1 = N3.frac (968286695139266409) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9a814eb0d763bc50
  have hBridge2 : q11EdgeS000G002082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G002082F02AtanDown = N3.frac (984015597) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (984015597 : Int) * (984015597 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (968286695139266409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G002082F02AtanDown * q11EdgeS000G002082F02AtanDown) = N3.frac (968286695139266409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082F02AtanDown ^ 2) = (q11EdgeS000G002082F02AtanDown * q11EdgeS000G002082F02AtanDown) := pow_two q11EdgeS000G002082F02AtanDown
  have hBridge10 : (q11EdgeS000G002082F02AtanDown ^ 2) = N3.frac (968286695139266409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (968286695139266409 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (968286695139266409 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082F02AtanP0 * (q11EdgeS000G002082F02AtanDown ^ 2)) = N3.frac (968286695139266409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (968286695139266409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (968286695139266409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082F02AtanP0 * (q11EdgeS000G002082F02AtanDown ^ 2)) = q11EdgeS000G002082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082F02AtanDown ^ 2) 0 q11EdgeS000G002082F02AtanP0 q11EdgeS000G002082F02AtanP1 q11EdgeS000G002082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6d218992547a6e12 : q11EdgeS000G002082F02AtanP2 = N3.frac (937579123983722646809651642675755281) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G002082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F02AtanP2_exact : (q11EdgeS000G002082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G002082F02AtanP2 := by
  have hBridge1 : q11EdgeS000G002082F02AtanP2 = N3.frac (937579123983722646809651642675755281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6d218992547a6e12
  have hBridge2 : q11EdgeS000G002082F02AtanP1 = N3.frac (968286695139266409) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9a814eb0d763bc50
  have hBridge3 : q11EdgeS000G002082F02AtanDown = N3.frac (984015597) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (984015597 : Int) * (984015597 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (968286695139266409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G002082F02AtanDown * q11EdgeS000G002082F02AtanDown) = N3.frac (968286695139266409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082F02AtanDown ^ 2) = (q11EdgeS000G002082F02AtanDown * q11EdgeS000G002082F02AtanDown) := pow_two q11EdgeS000G002082F02AtanDown
  have hBridge10 : (q11EdgeS000G002082F02AtanDown ^ 2) = N3.frac (968286695139266409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (968286695139266409 : Int) * (968286695139266409 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (937579123983722646809651642675755281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082F02AtanP1 * (q11EdgeS000G002082F02AtanDown ^ 2)) = N3.frac (937579123983722646809651642675755281) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (937579123983722646809651642675755281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (937579123983722646809651642675755281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082F02AtanP1 * (q11EdgeS000G002082F02AtanDown ^ 2)) = q11EdgeS000G002082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082F02AtanDown ^ 2) 1 q11EdgeS000G002082F02AtanP1 q11EdgeS000G002082F02AtanP2 q11EdgeS000G002082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d7861db8ad8dbf1a : q11EdgeS000G002082F02AtanP3 = N3.frac (907845391393767313226548710660983528484689884347655929) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G002082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F02AtanP3_exact : (q11EdgeS000G002082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G002082F02AtanP3 := by
  have hBridge1 : q11EdgeS000G002082F02AtanP3 = N3.frac (907845391393767313226548710660983528484689884347655929) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d7861db8ad8dbf1a
  have hBridge2 : q11EdgeS000G002082F02AtanP2 = N3.frac (937579123983722646809651642675755281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6d218992547a6e12
  have hBridge3 : q11EdgeS000G002082F02AtanDown = N3.frac (984015597) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (984015597 : Int) * (984015597 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (968286695139266409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G002082F02AtanDown * q11EdgeS000G002082F02AtanDown) = N3.frac (968286695139266409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082F02AtanDown ^ 2) = (q11EdgeS000G002082F02AtanDown * q11EdgeS000G002082F02AtanDown) := pow_two q11EdgeS000G002082F02AtanDown
  have hBridge10 : (q11EdgeS000G002082F02AtanDown ^ 2) = N3.frac (968286695139266409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (937579123983722646809651642675755281 : Int) * (968286695139266409 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (907845391393767313226548710660983528484689884347655929 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082F02AtanP2 * (q11EdgeS000G002082F02AtanDown ^ 2)) = N3.frac (907845391393767313226548710660983528484689884347655929) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (907845391393767313226548710660983528484689884347655929 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (907845391393767313226548710660983528484689884347655929 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082F02AtanP2 * (q11EdgeS000G002082F02AtanDown ^ 2)) = q11EdgeS000G002082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082F02AtanDown ^ 2) 2 q11EdgeS000G002082F02AtanP2 q11EdgeS000G002082F02AtanP3 q11EdgeS000G002082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_702c27cc3973f818 : q11EdgeS000G002082F02AtanP4 = N3.frac (879054613730084762909774115997074648643213918635135962160288003799388961) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G002082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F02AtanP4_exact : (q11EdgeS000G002082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G002082F02AtanP4 := by
  have hBridge1 : q11EdgeS000G002082F02AtanP4 = N3.frac (879054613730084762909774115997074648643213918635135962160288003799388961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_702c27cc3973f818
  have hBridge2 : q11EdgeS000G002082F02AtanP3 = N3.frac (907845391393767313226548710660983528484689884347655929) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d7861db8ad8dbf1a
  have hBridge3 : q11EdgeS000G002082F02AtanDown = N3.frac (984015597) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (984015597 : Int) * (984015597 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (968286695139266409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G002082F02AtanDown * q11EdgeS000G002082F02AtanDown) = N3.frac (968286695139266409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082F02AtanDown ^ 2) = (q11EdgeS000G002082F02AtanDown * q11EdgeS000G002082F02AtanDown) := pow_two q11EdgeS000G002082F02AtanDown
  have hBridge10 : (q11EdgeS000G002082F02AtanDown ^ 2) = N3.frac (968286695139266409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (907845391393767313226548710660983528484689884347655929 : Int) * (968286695139266409 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (879054613730084762909774115997074648643213918635135962160288003799388961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082F02AtanP3 * (q11EdgeS000G002082F02AtanDown ^ 2)) = N3.frac (879054613730084762909774115997074648643213918635135962160288003799388961) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (879054613730084762909774115997074648643213918635135962160288003799388961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (879054613730084762909774115997074648643213918635135962160288003799388961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082F02AtanP3 * (q11EdgeS000G002082F02AtanDown ^ 2)) = q11EdgeS000G002082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082F02AtanDown ^ 2) 3 q11EdgeS000G002082F02AtanP3 q11EdgeS000G002082F02AtanP4 q11EdgeS000G002082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_beaa03db1f158a38 : q11EdgeS000G002082F02AtanP5 = N3.frac (851176886775628176516834762171414673339085880274691836342963898123880972761093151992711049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G002082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F02AtanP5_exact : (q11EdgeS000G002082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G002082F02AtanP5 := by
  have hBridge1 : q11EdgeS000G002082F02AtanP5 = N3.frac (851176886775628176516834762171414673339085880274691836342963898123880972761093151992711049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_beaa03db1f158a38
  have hBridge2 : q11EdgeS000G002082F02AtanP4 = N3.frac (879054613730084762909774115997074648643213918635135962160288003799388961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_702c27cc3973f818
  have hBridge3 : q11EdgeS000G002082F02AtanDown = N3.frac (984015597) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (984015597 : Int) * (984015597 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (968286695139266409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G002082F02AtanDown * q11EdgeS000G002082F02AtanDown) = N3.frac (968286695139266409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082F02AtanDown ^ 2) = (q11EdgeS000G002082F02AtanDown * q11EdgeS000G002082F02AtanDown) := pow_two q11EdgeS000G002082F02AtanDown
  have hBridge10 : (q11EdgeS000G002082F02AtanDown ^ 2) = N3.frac (968286695139266409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (879054613730084762909774115997074648643213918635135962160288003799388961 : Int) * (968286695139266409 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (851176886775628176516834762171414673339085880274691836342963898123880972761093151992711049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082F02AtanP4 * (q11EdgeS000G002082F02AtanDown ^ 2)) = N3.frac (851176886775628176516834762171414673339085880274691836342963898123880972761093151992711049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (851176886775628176516834762171414673339085880274691836342963898123880972761093151992711049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (851176886775628176516834762171414673339085880274691836342963898123880972761093151992711049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082F02AtanP4 * (q11EdgeS000G002082F02AtanDown ^ 2)) = q11EdgeS000G002082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082F02AtanDown ^ 2) 4 q11EdgeS000G002082F02AtanP4 q11EdgeS000G002082F02AtanP5 q11EdgeS000G002082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3b31e540ae5461c6 : q11EdgeS000G002082F02AtanP6 = N3.frac (824183254674902562033403868586787842895990045338189580244469665047789682196578652950019103918709116968853041) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G002082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F02AtanP6_exact : (q11EdgeS000G002082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G002082F02AtanP6 := by
  have hBridge1 : q11EdgeS000G002082F02AtanP6 = N3.frac (824183254674902562033403868586787842895990045338189580244469665047789682196578652950019103918709116968853041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3b31e540ae5461c6
  have hBridge2 : q11EdgeS000G002082F02AtanP5 = N3.frac (851176886775628176516834762171414673339085880274691836342963898123880972761093151992711049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_beaa03db1f158a38
  have hBridge3 : q11EdgeS000G002082F02AtanDown = N3.frac (984015597) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (984015597 : Int) * (984015597 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (968286695139266409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G002082F02AtanDown * q11EdgeS000G002082F02AtanDown) = N3.frac (968286695139266409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082F02AtanDown ^ 2) = (q11EdgeS000G002082F02AtanDown * q11EdgeS000G002082F02AtanDown) := pow_two q11EdgeS000G002082F02AtanDown
  have hBridge10 : (q11EdgeS000G002082F02AtanDown ^ 2) = N3.frac (968286695139266409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (851176886775628176516834762171414673339085880274691836342963898123880972761093151992711049 : Int) * (968286695139266409 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (824183254674902562033403868586787842895990045338189580244469665047789682196578652950019103918709116968853041 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082F02AtanP5 * (q11EdgeS000G002082F02AtanDown ^ 2)) = N3.frac (824183254674902562033403868586787842895990045338189580244469665047789682196578652950019103918709116968853041) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (824183254674902562033403868586787842895990045338189580244469665047789682196578652950019103918709116968853041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (824183254674902562033403868586787842895990045338189580244469665047789682196578652950019103918709116968853041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082F02AtanP5 * (q11EdgeS000G002082F02AtanDown ^ 2)) = q11EdgeS000G002082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082F02AtanDown ^ 2) 5 q11EdgeS000G002082F02AtanP5 q11EdgeS000G002082F02AtanP6 q11EdgeS000G002082F02AtanP5_exact hBridge19
def q11EdgeS000G002082F02AtanSeries : QI := ⟨((15374601458681368125769172919009671200548204788030971035456753797624027821841955256689017085810191519759096114992450542070295425361394979973379744126920326947 : Rat) / (5005 * 2 ^ 520)), ((15374601474305719620100714037074565336287479214890176749326954077775052345632463496576471093273973307610174344843356425528788594925171763474873153854460625117 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G002082F02AtanShifted : QI := ⟨((15374601458681368125769172919009671200548204788030971035456753797624027821841955256689017085810191519759096114992450542070295425361394979973379744126920326947 : Rat) / (5005 * 2 ^ 520)), ((15374601474305719620100714037074565336287479214890176749326954077775052345632463496576471093273973307610174344843356425528788594925171763474873153854460625117 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G002082F02AtanPositive : QI := ⟨((514403930048101613387748822303331607046563428476292984502354621512160166803048631942299795494745265187065219510124329154572478402338481205547584087960542659920449642458062423 : Rat) / (95462799072265625 * 2 ^ 520)), ((514403930048399624244000106365534998087259578458275504383506851001929036841249749119747048971645879985420982101174045264851788881804913414938052347477716327902071051473576361 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G002082F02AtanValue : QI := ⟨((1726124810843 : Rat) / 1099511627776), ((1726124810845 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_555dbf0848ada459 : q11EdgeS000G002082F02AtanSeries.lo = N3.frac (15374601458681368125769172919009671200548204788030971035456753797624027821841955256689017085810191519759096114992450542070295425361394979973379744126920326947) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G002082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e93ae9fe2d767381 : q11EdgeS000G002082F02AtanSeries.hi = N3.frac (15374601474305719620100714037074565336287479214890176749326954077775052345632463496576471093273973307610174344843356425528788594925171763474873153854460625117) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G002082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F02AtanSeries_exact : atser q11EdgeS000G002082F02AtanRatio = q11EdgeS000G002082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G002082F02AtanRatio q11EdgeS000G002082F02AtanDown q11EdgeS000G002082F02AtanUp q11EdgeS000G002082F02AtanH0 q11EdgeS000G002082F02AtanP6 q11EdgeS000G002082F02AtanSeries
    q11EdgeS000G002082F02AtanDown_exact q11EdgeS000G002082F02AtanUp_exact q11EdgeS000G002082F02AtanH0_exact q11EdgeS000G002082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082F02AtanDown = N3.frac (984015597) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G002082F02AtanUp = N3.frac (492007799) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G002082F02AtanH0 = N3.frac (994165937638449451719112169865221342224758188832125260697166490973814150165358611612950763438444544824073965283502878947397) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_edf9c9404adff185
  have hBridge7 : q11EdgeS000G002082F02AtanP6 = N3.frac (824183254674902562033403868586787842895990045338189580244469665047789682196578652950019103918709116968853041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3b31e540ae5461c6
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (984015597 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 984015597 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G002082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (984015597 : Int) * (994165937638449451719112169865221342224758188832125260697166490973814150165358611612950763438444544824073965283502878947397 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (978274788642363607387704838139891188606436737364282471183702920823992842342013002925408878416486781526454402920603359678641590551009 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G002082F02AtanDown * q11EdgeS000G002082F02AtanH0) = N3.frac (978274788642363607387704838139891188606436737364282471183702920823992842342013002925408878416486781526454402920603359678641590551009) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (984015597 : Int) * (824183254674902562033403868586787842895990045338189580244469665047789682196578652950019103918709116968853041 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (811009177386327285496129441689537585539639853369515686703441223400390797657106614540068859703973591203448755544880477 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G002082F02AtanDown * q11EdgeS000G002082F02AtanP6) = N3.frac (811009177386327285496129441689537585539639853369515686703441223400390797657106614540068859703973591203448755544880477) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (811009177386327285496129441689537585539639853369515686703441223400390797657106614540068859703973591203448755544880477 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (811009177386327285496129441689537585539639853369515686703441223400390797657106614540068859703973591203448755544880477 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G002082F02AtanDown * q11EdgeS000G002082F02AtanP6) / (13 : Rat)) = N3.frac (811009177386327285496129441689537585539639853369515686703441223400390797657106614540068859703973591203448755544880477) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((978274788642363607387704838139891188606436737364282471183702920823992842342013002925408878416486781526454402920603359678641590551009 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (811009177386327285496129441689537585539639853369515686703441223400390797657106614540068859703973591203448755544880477 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (15374601458681368125769172919009671200548204788030971035456753797624027821841955256689017085810191519759096114992450542070295425361394979973379744126920326947 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G002082F02AtanDown * q11EdgeS000G002082F02AtanH0) - ((q11EdgeS000G002082F02AtanDown * q11EdgeS000G002082F02AtanP6) / (13 : Rat))) = N3.frac (15374601458681368125769172919009671200548204788030971035456753797624027821841955256689017085810191519759096114992450542070295425361394979973379744126920326947) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((978274788642363607387704838139891188606436737364282471183702920823992842342013002925408878416486781526454402920603359678641590551009 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (811009177386327285496129441689537585539639853369515686703441223400390797657106614540068859703973591203448755544880477 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (15374601458681368125769172919009671201172681854618443045288773467724971762707477943783544164571841261777397029188422635266148447333454645200035285896478294237 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G002082F02AtanDown * q11EdgeS000G002082F02AtanH0) + ((q11EdgeS000G002082F02AtanDown * q11EdgeS000G002082F02AtanP6) / (13 : Rat))) = N3.frac (15374601458681368125769172919009671201172681854618443045288773467724971762707477943783544164571841261777397029188422635266148447333454645200035285896478294237) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((492007799 : Int) * 1099511627776 - (984015597 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G002082F02AtanUp - q11EdgeS000G002082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((15374601458681368125769172919009671201172681854618443045288773467724971762707477943783544164571841261777397029188422635266148447333454645200035285896478294237 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (15374601474305719620100714037074565336287479214890176749326954077775052345632463496576471093273973307610174344843356425528788594925171763474873153854460625117 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G002082F02AtanDown * q11EdgeS000G002082F02AtanH0) + ((q11EdgeS000G002082F02AtanDown * q11EdgeS000G002082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G002082F02AtanUp - q11EdgeS000G002082F02AtanDown)) = N3.frac (15374601474305719620100714037074565336287479214890176749326954077775052345632463496576471093273973307610174344843356425528788594925171763474873153854460625117) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G002082F02AtanSeries.lo = N3.frac (15374601458681368125769172919009671200548204788030971035456753797624027821841955256689017085810191519759096114992450542070295425361394979973379744126920326947) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_555dbf0848ada459
  have hBridge52 : q11EdgeS000G002082F02AtanSeries.hi = N3.frac (15374601474305719620100714037074565336287479214890176749326954077775052345632463496576471093273973307610174344843356425528788594925171763474873153854460625117) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e93ae9fe2d767381
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (15374601458681368125769172919009671200548204788030971035456753797624027821841955256689017085810191519759096114992450542070295425361394979973379744126920326947 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (15374601458681368125769172919009671200548204788030971035456753797624027821841955256689017085810191519759096114992450542070295425361394979973379744126920326947 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G002082F02AtanDown * q11EdgeS000G002082F02AtanH0) - ((q11EdgeS000G002082F02AtanDown * q11EdgeS000G002082F02AtanP6) / (13 : Rat))) = q11EdgeS000G002082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (15374601474305719620100714037074565336287479214890176749326954077775052345632463496576471093273973307610174344843356425528788594925171763474873153854460625117 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (15374601474305719620100714037074565336287479214890176749326954077775052345632463496576471093273973307610174344843356425528788594925171763474873153854460625117 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G002082F02AtanDown * q11EdgeS000G002082F02AtanH0) + ((q11EdgeS000G002082F02AtanDown * q11EdgeS000G002082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G002082F02AtanUp - q11EdgeS000G002082F02AtanDown)) = q11EdgeS000G002082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_79b44652616aa124 : q11EdgeS000G002082F02AtanShifted.lo = N3.frac (15374601458681368125769172919009671200548204788030971035456753797624027821841955256689017085810191519759096114992450542070295425361394979973379744126920326947) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G002082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6ba450e5f8f6933a : q11EdgeS000G002082F02AtanShifted.hi = N3.frac (15374601474305719620100714037074565336287479214890176749326954077775052345632463496576471093273973307610174344843356425528788594925171763474873153854460625117) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G002082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F02AtanShifted_exact : atanS q11EdgeS000G002082F02AtanReduced = q11EdgeS000G002082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G002082F02AtanReduced q11EdgeS000G002082F02AtanRatio q11EdgeS000G002082F02AtanIndex q11EdgeS000G002082F02AtanSeries q11EdgeS000G002082F02AtanShifted
    q11EdgeS000G002082F02AtanIndex_exact q11EdgeS000G002082F02AtanRatio_exact q11EdgeS000G002082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082F02AtanSeries.lo = N3.frac (15374601458681368125769172919009671200548204788030971035456753797624027821841955256689017085810191519759096114992450542070295425361394979973379744126920326947) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_555dbf0848ada459
  have hBridge5 : q11EdgeS000G002082F02AtanSeries.hi = N3.frac (15374601474305719620100714037074565336287479214890176749326954077775052345632463496576471093273973307610174344843356425528788594925171763474873153854460625117) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e93ae9fe2d767381
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (15374601458681368125769172919009671200548204788030971035456753797624027821841955256689017085810191519759096114992450542070295425361394979973379744126920326947 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (15374601458681368125769172919009671200548204788030971035456753797624027821841955256689017085810191519759096114992450542070295425361394979973379744126920326947 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G002082F02AtanSeries.lo) = N3.frac (15374601458681368125769172919009671200548204788030971035456753797624027821841955256689017085810191519759096114992450542070295425361394979973379744126920326947) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (15374601474305719620100714037074565336287479214890176749326954077775052345632463496576471093273973307610174344843356425528788594925171763474873153854460625117 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (15374601474305719620100714037074565336287479214890176749326954077775052345632463496576471093273973307610174344843356425528788594925171763474873153854460625117 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G002082F02AtanSeries.hi) = N3.frac (15374601474305719620100714037074565336287479214890176749326954077775052345632463496576471093273973307610174344843356425528788594925171763474873153854460625117) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G002082F02AtanShifted.lo = N3.frac (15374601458681368125769172919009671200548204788030971035456753797624027821841955256689017085810191519759096114992450542070295425361394979973379744126920326947) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_79b44652616aa124
  have hBridge17 : q11EdgeS000G002082F02AtanShifted.hi = N3.frac (15374601474305719620100714037074565336287479214890176749326954077775052345632463496576471093273973307610174344843356425528788594925171763474873153854460625117) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6ba450e5f8f6933a
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (15374601458681368125769172919009671200548204788030971035456753797624027821841955256689017085810191519759096114992450542070295425361394979973379744126920326947 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (15374601458681368125769172919009671200548204788030971035456753797624027821841955256689017085810191519759096114992450542070295425361394979973379744126920326947 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G002082F02AtanSeries.lo) = q11EdgeS000G002082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (15374601474305719620100714037074565336287479214890176749326954077775052345632463496576471093273973307610174344843356425528788594925171763474873153854460625117 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (15374601474305719620100714037074565336287479214890176749326954077775052345632463496576471093273973307610174344843356425528788594925171763474873153854460625117 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G002082F02AtanSeries.hi) = q11EdgeS000G002082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G002082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_455d430d58895904 : q11EdgeS000G002082F02AtanPositive.lo = N3.frac (514403930048101613387748822303331607046563428476292984502354621512160166803048631942299795494745265187065219510124329154572478402338481205547584087960542659920449642458062423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G002082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ad9aead8739c58cc : q11EdgeS000G002082F02AtanPositive.hi = N3.frac (514403930048399624244000106365534998087259578458275504383506851001929036841249749119747048971645879985420982101174045264851788881804913414938052347477716327902071051473576361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G002082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082F02AtanPositive_exact : atanP q11EdgeS000G002082F02AtanMagnitude = q11EdgeS000G002082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G002082F02AtanMagnitude q11EdgeS000G002082F02AtanReduced q11EdgeS000G002082F02AtanShifted q11EdgeS000G002082F02AtanPositive
    q11EdgeS000G002082F02AtanReduced_exact q11EdgeS000G002082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082F02AtanMagnitude = N3.frac (6133010799451343451629) (5488780775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5488780775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5488780774999999999 rfl
  have hInt7 : (1 : Int) * 5488780775000000000 < (6133010799451343451629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6127522018676343451628 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G002082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G002082F02AtanShifted.lo = N3.frac (15374601458681368125769172919009671200548204788030971035456753797624027821841955256689017085810191519759096114992450542070295425361394979973379744126920326947) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_79b44652616aa124
  have hBridge24 : q11EdgeS000G002082F02AtanShifted.hi = N3.frac (15374601474305719620100714037074565336287479214890176749326954077775052345632463496576471093273973307610174344843356425528788594925171763474873153854460625117) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6ba450e5f8f6933a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (15374601474305719620100714037074565336287479214890176749326954077775052345632463496576471093273973307610174344843356425528788594925171763474873153854460625117 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (514403930048101613387748822303331607046563428476292984502354621512160166803048631942299795494745265187065219510124329154572478402338481205547584087960542659920449642458062423 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G002082F02AtanShifted.hi) = N3.frac (514403930048101613387748822303331607046563428476292984502354621512160166803048631942299795494745265187065219510124329154572478402338481205547584087960542659920449642458062423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (15374601458681368125769172919009671200548204788030971035456753797624027821841955256689017085810191519759096114992450542070295425361394979973379744126920326947 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (514403930048399624244000106365534998087259578458275504383506851001929036841249749119747048971645879985420982101174045264851788881804913414938052347477716327902071051473576361 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G002082F02AtanShifted.lo) = N3.frac (514403930048399624244000106365534998087259578458275504383506851001929036841249749119747048971645879985420982101174045264851788881804913414938052347477716327902071051473576361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G002082F02AtanPositive.lo = N3.frac (514403930048101613387748822303331607046563428476292984502354621512160166803048631942299795494745265187065219510124329154572478402338481205547584087960542659920449642458062423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_455d430d58895904
  have hBridge46 : q11EdgeS000G002082F02AtanPositive.hi = N3.frac (514403930048399624244000106365534998087259578458275504383506851001929036841249749119747048971645879985420982101174045264851788881804913414938052347477716327902071051473576361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ad9aead8739c58cc
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (514403930048101613387748822303331607046563428476292984502354621512160166803048631942299795494745265187065219510124329154572478402338481205547584087960542659920449642458062423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (514403930048101613387748822303331607046563428476292984502354621512160166803048631942299795494745265187065219510124329154572478402338481205547584087960542659920449642458062423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G002082F02AtanShifted.hi) = q11EdgeS000G002082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (514403930048399624244000106365534998087259578458275504383506851001929036841249749119747048971645879985420982101174045264851788881804913414938052347477716327902071051473576361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (514403930048399624244000106365534998087259578458275504383506851001929036841249749119747048971645879985420982101174045264851788881804913414938052347477716327902071051473576361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G002082F02AtanShifted.lo) = q11EdgeS000G002082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G002082F02AtanValue_exact : atanI q11EdgeS000G002082F02AtanArgument = q11EdgeS000G002082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G002082F02AtanArgument q11EdgeS000G002082F02AtanMagnitude q11EdgeS000G002082F02AtanPositive q11EdgeS000G002082F02AtanValue
    q11EdgeS000G002082F02AtanMagnitude_exact q11EdgeS000G002082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082F02AtanArgument = N3.frac (6133010799451343451629) (5488780775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5488780775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5488780774999999999 rfl
  have hInt7 : (0 : Int) * 5488780775000000000 ≤ (6133010799451343451629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6133010799451343451629 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G002082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G002082F02AtanPositive.lo = N3.frac (514403930048101613387748822303331607046563428476292984502354621512160166803048631942299795494745265187065219510124329154572478402338481205547584087960542659920449642458062423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_455d430d58895904
  have hBridge10 : q11EdgeS000G002082F02AtanPositive.hi = N3.frac (514403930048399624244000106365534998087259578458275504383506851001929036841249749119747048971645879985420982101174045264851788881804913414938052347477716327902071051473576361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ad9aead8739c58cc
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1726124810843 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (514403930048101613387748822303331607046563428476292984502354621512160166803048631942299795494745265187065219510124329154572478402338481205547584087960542659920449642458062423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 174778091258004595866336901118927640939407607951194364385848780347981519329089666280098817279600136565401443688130656543528769058452591213322410951385184248901416527748661248 rfl
  have hInt13 : (514403930048101613387748822303331607046563428476292984502354621512160166803048631942299795494745265187065219510124329154572478402338481205547584087960542659920449642458062423 : Int) * 1099511627776 < ((1726124810843 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 152888308592399205321983387533515034197478260857716421041428685598441473691018256663716518962222869565402313393038106564493878321790536631315774660311353351098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G002082F02AtanPositive.lo) = N3.frac (1726124810843) 1099511627776 := root129_rdn_cert (1726124810843 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1726124810845 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (514403930048399624244000106365534998087259578458275504383506851001929036841249749119747048971645879985420982101174045264851788881804913414938052347477716327902071051473576361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 174778093059369679201432732809363492708355245246253487705851548116264176945726050103754073353075665269478455562857684728538024176279292169273448849045774527319828135344603135 rfl
  have hInt17 : (514403930048399624244000106365534998087259578458275504383506851001929036841249749119747048971645879985420982101174045264851788881804913414938052347477716327902071051473576361 : Int) * 1099511627776 ≤ (1726124810845 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 152888306791034121986887555843079182428530623562657297721425917830158816074381872840061262888747340861325301518311078379484623203963835675364736762650763072680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G002082F02AtanPositive.hi) = N3.frac (1726124810845) 1099511627776 := root129_rup_cert (1726124810845 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G002082F02AtanValue.lo = N3.frac (1726124810843) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G002082F02AtanValue.hi = N3.frac (1726124810845) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1726124810843 : Int) * 1099511627776 = (1726124810843 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G002082F02AtanPositive.lo) = q11EdgeS000G002082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1726124810845 : Int) * 1099511627776 = (1726124810845 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G002082F02AtanPositive.hi) = q11EdgeS000G002082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G002082F02 : EV := ⟨⟨((1596660347051 : Rat) / 549755813888), ((1596660347103 : Rat) / 549755813888)⟩, ⟨((437204020225 : Rat) / 274877906944), ((1748816080921 : Rat) / 1099511627776)⟩, ⟨((1726124810843 : Rat) / 1099511627776), ((1726124810845 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G002082F02AtU_exact : edge q11EdgeS000G002082F02U q11EdgeS000G002082Y = q11EdgeS000G002082F02 := by
  refine q11Edge082_exact q11EdgeS000G002082F02U q11EdgeS000G002082Y q11EdgeS000G002082F02LogArgument q11EdgeS000G002082F02AtanArgument q11EdgeS000G002082F02LogValue q11EdgeS000G002082F02AtanValue q11EdgeS000G002082F02
    q11EdgeS000G002082F02LogArgument_exact q11EdgeS000G002082F02AtanArgument_exact q11EdgeS000G002082F02LogValue_exact q11EdgeS000G002082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082F02U = N3.frac (6133010799451343451629) (1250004595902350605000) := rfl
  have hBridge5 : q11EdgeS000G002082Y = N3.frac (1097756155000000) (250000919180470121) := rfl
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
  have hInt17 : 0 < (1250004595902350605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250004595902350604999 rfl
  have hInt18 : (0 : Int) * 1250004595902350605000 ≤ (6133010799451343451629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6133010799451343451629 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G002082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250000919180470121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250000919180470120 rfl
  have hInt22 : (0 : Int) * 250000919180470121 ≤ (1097756155000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1097756155000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G002082F02LogValue.lo = N3.frac (437204020225) (137438953472) := rfl
  have hBridge25 : q11EdgeS000G002082F02LogValue.hi = N3.frac (1748816080921) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (437204020225 : Int) * (274877906944 : Int) = (437204020225 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F02LogValue.lo) = N3.frac (437204020225) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1748816080921 : Int) * (1099511627776 : Int) = (1748816080921 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F02LogValue.hi) = N3.frac (1748816080921) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G002082F02AtanValue.lo = N3.frac (1726124810843) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G002082F02AtanValue.hi = N3.frac (1726124810845) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((437204020225 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (162326113281 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F02LogValue.lo) - (1 : Rat)) = N3.frac (162326113281) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (343598646992018653312052101120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6133010799451343451629 : Int) * (162326113281 : Int) * (343598646992018653312052101120000 : Int) = (995547805785335149776766597984749 : Int) * 1250004595902350605000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS000G002082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F02LogValue.lo) - (1 : Rat))) = N3.frac (995547805785335149776766597984749) (343598646992018653312052101120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4294983087400233166400651264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1097756155000000 : Int) * (1726124810843 : Int) * (4294983087400233166400651264 : Int) = (29607252115642406072890625 : Int) * 250000919180470121 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G002082Y * q11EdgeS000G002082F02AtanValue.lo) = N3.frac (29607252115642406072890625) (4294983087400233166400651264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (343598646992018653312052101120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4294983087400233166400651264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (343598646992018653312052101120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((995547805785335149776766597984749 : Int) * 4294983087400233166400651264 + (29607252115642406072890625 : Int) * 343598646992018653312052101120000) * (343598646992018653312052101120000 : Int) = (997916385954586542262597847984749 : Int) * 343598646992018653312052101120000 * 4294983087400233166400651264 := rfl
  have hBridge57 : ((q11EdgeS000G002082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082F02AtanValue.lo)) = N3.frac (997916385954586542262597847984749) (343598646992018653312052101120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1748816080921 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (649304453145 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F02LogValue.hi) - (1 : Rat)) = N3.frac (649304453145) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (274878917593614922649641680896000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6133010799451343451629 : Int) * (649304453145 : Int) * (274878917593614922649641680896000 : Int) = (796438244654026765179108920884641 : Int) * 1250004595902350605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G002082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F02LogValue.hi) - (1 : Rat))) = N3.frac (796438244654026765179108920884641) (274878917593614922649641680896000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4294983087400233166400651264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1097756155000000 : Int) * (1726124810845 : Int) * (4294983087400233166400651264 : Int) = (29607252115676710952734375 : Int) * 250000919180470121 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G002082Y * q11EdgeS000G002082F02AtanValue.hi) = N3.frac (29607252115676710952734375) (4294983087400233166400651264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (274878917593614922649641680896000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4294983087400233166400651264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (274878917593614922649641680896000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((796438244654026765179108920884641 : Int) * 4294983087400233166400651264 + (29607252115676710952734375 : Int) * 274878917593614922649641680896000) * (274878917593614922649641680896000 : Int) = (798333108789430074680083920884641 : Int) * 274878917593614922649641680896000 * 4294983087400233166400651264 := rfl
  have hBridge77 : ((q11EdgeS000G002082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082F02AtanValue.hi)) = N3.frac (798333108789430074680083920884641) (274878917593614922649641680896000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (343598646992018653312052101120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3193320694102 : Int) * 343598646992018653312052101120000 ≤ (997916385954586542262597847984749 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 209432247638861129680082618548224 rfl
  have hInt80 : (997916385954586542262597847984749 : Int) * 1099511627776 < ((3193320694102 : Int)+1) * 343598646992018653312052101120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 134166399353157523631969482571775 rfl
  have hBridge81 : (rdn ((q11EdgeS000G002082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082F02AtanValue.lo))) = N3.frac (3193320694102) 1099511627776 := root129_rdn_cert (3193320694102 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (274878917593614922649641680896000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3193320694206 : Int)-1) * 274878917593614922649641680896000 < (798333108789430074680083920884641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 179361363827163866838221419708415 rfl
  have hInt84 : (798333108789430074680083920884641 : Int) * 1099511627776 ≤ (3193320694206 : Int) * 274878917593614922649641680896000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95517553766451055811420261187584 rfl
  have hBridge85 : (rup ((q11EdgeS000G002082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082F02AtanValue.hi))) = N3.frac (3193320694206) 1099511627776 := root129_rup_cert (3193320694206 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G002082F02.g.lo = N3.frac (1596660347051) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3193320694102 : Int) * 549755813888 = (1596660347051 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G002082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082F02AtanValue.lo))) = q11EdgeS000G002082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G002082F02.g.hi = N3.frac (1596660347103) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3193320694206 : Int) * 549755813888 = (1596660347103 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G002082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082F02AtanValue.hi))) = q11EdgeS000G002082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G002082F02.l.lo = N3.frac (437204020225) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (437204020225 : Int) * 274877906944 = (437204020225 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F02LogValue.lo) = q11EdgeS000G002082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G002082F02.l.hi = N3.frac (1748816080921) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1748816080921 : Int) * 1099511627776 = (1748816080921 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082F02LogValue.hi) = q11EdgeS000G002082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G002082F02.a.lo = N3.frac (1726124810843) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1726124810843 : Int) * 1099511627776 = (1726124810843 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G002082F02AtanValue.lo = q11EdgeS000G002082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G002082F02.a.hi = N3.frac (1726124810845) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1726124810845 : Int) * 1099511627776 = (1726124810845 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G002082F02AtanValue.hi = q11EdgeS000G002082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G002082F02_exact : edge (q11EdgeS000G002082X + frequencyEdge 2) q11EdgeS000G002082Y = q11EdgeS000G002082F02 := by
  rw [q11EdgeS000G002082F02U_exact]
  exact q11EdgeS000G002082F02AtU_exact

end Li2Lean.P0.Q11Data
end
