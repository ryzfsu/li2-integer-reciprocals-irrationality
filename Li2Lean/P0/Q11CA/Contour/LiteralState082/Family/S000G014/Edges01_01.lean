/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G014.Coordinates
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
def q11EdgeS000G014082P01U : Rat := ((5078337588651618316807 : Rat) / 2500309237144671902500)
def q11EdgeS000G014082P01LogArgument : Rat := ((25793566840587868136715791913830387818675249 : Rat) / 6251546281350971157331156744372969506250000)
def q11EdgeS000G014082P01AtanArgument : Rat := ((5078337588651618316807 : Rat) / 63672413775000000000)
theorem q11EdgeS000G014082P01U_exact : q11EdgeS000G014082X - pinnedEdge 1 = q11EdgeS000G014082P01U := by
  have hBridge1 : q11EdgeS000G014082X = N3.frac (12031907105161740560489) (5000618474289343805000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2500309237144671902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031907105161740560489 : Int) * 32 - (12 : Int) * 5000618474289343805000) * (2500309237144671902500 : Int) = (5078337588651618316807 : Int) * 5000618474289343805000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G014082X - pinnedEdge 1) = N3.frac (5078337588651618316807) (2500309237144671902500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G014082P01U = N3.frac (5078337588651618316807) (2500309237144671902500) := rfl
  have hInt9 : (2500309237144671902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2500309237144671902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5078337588651618316807 : Int) * 2500309237144671902500 = (5078337588651618316807 : Int) * 2500309237144671902500 := rfl
  have hBridge12 : (q11EdgeS000G014082X - pinnedEdge 1) = q11EdgeS000G014082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G014082P01LogArgument_exact : q11EdgeS000G014082P01U ^ 2 + q11EdgeS000G014082Y ^ 2 = q11EdgeS000G014082P01LogArgument := by
  have hBridge1 : q11EdgeS000G014082P01U = N3.frac (5078337588651618316807) (2500309237144671902500) := rfl
  have hInt2 : (2500309237144671902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2500309237144671902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6251546281350971157331156744372969506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5078337588651618316807 : Int) * (5078337588651618316807 : Int) * (6251546281350971157331156744372969506250000 : Int) = (25789512664311933326965166913830387818675249 : Int) * 2500309237144671902500 * 2500309237144671902500 := rfl
  have hBridge6 : (q11EdgeS000G014082P01U * q11EdgeS000G014082P01U) = N3.frac (25789512664311933326965166913830387818675249) (6251546281350971157331156744372969506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P01U ^ 2) = (q11EdgeS000G014082P01U * q11EdgeS000G014082P01U) := pow_two q11EdgeS000G014082P01U
  have hBridge8 : (q11EdgeS000G014082P01U ^ 2) = N3.frac (25789512664311933326965166913830387818675249) (6251546281350971157331156744372969506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082Y = N3.frac (25468965510000000) (1000123694857868761) := rfl
  have hInt10 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000247405016155385172985079099675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25468965510000000 : Int) * (25468965510000000 : Int) * (1000247405016155385172985079099675121 : Int) = (648668204149569560100000000000000 : Int) * 1000123694857868761 * 1000123694857868761 := rfl
  have hBridge14 : (q11EdgeS000G014082Y * q11EdgeS000G014082Y) = N3.frac (648668204149569560100000000000000) (1000247405016155385172985079099675121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G014082Y ^ 2) = (q11EdgeS000G014082Y * q11EdgeS000G014082Y) := pow_two q11EdgeS000G014082Y
  have hBridge16 : (q11EdgeS000G014082Y ^ 2) = N3.frac (648668204149569560100000000000000) (1000247405016155385172985079099675121) := hBridge15.trans hBridge14
  have hInt17 : (6251546281350971157331156744372969506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000247405016155385172985079099675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6251546281350971157331156744372969506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25789512664311933326965166913830387818675249 : Int) * 1000247405016155385172985079099675121 + (648668204149569560100000000000000 : Int) * 6251546281350971157331156744372969506250000) * (6251546281350971157331156744372969506250000 : Int) = (25793566840587868136715791913830387818675249 : Int) * 6251546281350971157331156744372969506250000 * 1000247405016155385172985079099675121 := rfl
  have hBridge21 : ((q11EdgeS000G014082P01U ^ 2) + (q11EdgeS000G014082Y ^ 2)) = N3.frac (25793566840587868136715791913830387818675249) (6251546281350971157331156744372969506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G014082P01LogArgument = N3.frac (25793566840587868136715791913830387818675249) (6251546281350971157331156744372969506250000) := rfl
  have hInt23 : (6251546281350971157331156744372969506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6251546281350971157331156744372969506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25793566840587868136715791913830387818675249 : Int) * 6251546281350971157331156744372969506250000 = (25793566840587868136715791913830387818675249 : Int) * 6251546281350971157331156744372969506250000 := rfl
  have hBridge26 : ((q11EdgeS000G014082P01U ^ 2) + (q11EdgeS000G014082Y ^ 2)) = q11EdgeS000G014082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G014082P01AtanArgument_exact : q11EdgeS000G014082P01U / q11EdgeS000G014082Y = q11EdgeS000G014082P01AtanArgument := by
  have hBridge1 : q11EdgeS000G014082P01U = N3.frac (5078337588651618316807) (2500309237144671902500) := rfl
  have hBridge2 : q11EdgeS000G014082Y = N3.frac (25468965510000000) (1000123694857868761) := rfl
  have hInt3 : (2500309237144671902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (63672413775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (25468965510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5078337588651618316807 : Int) * 1000123694857868761 * (63672413775000000000 : Int) = (5078337588651618316807 : Int) * 2500309237144671902500 * (25468965510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G014082P01U / q11EdgeS000G014082Y) = N3.frac (5078337588651618316807) (63672413775000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G014082P01AtanArgument = N3.frac (5078337588651618316807) (63672413775000000000) := rfl
  have hInt10 : (63672413775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (63672413775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5078337588651618316807 : Int) * 63672413775000000000 = (5078337588651618316807 : Int) * 63672413775000000000 := rfl
  have hBridge13 : (q11EdgeS000G014082P01U / q11EdgeS000G014082Y) = q11EdgeS000G014082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G014082P01LogK : Int := 2
def q11EdgeS000G014082P01LogDown : Rat := ((567066238229 : Rat) / 549755813888)
def q11EdgeS000G014082P01LogUp : Rat := ((1134132476459 : Rat) / 1099511627776)
def q11EdgeS000G014082P01LogY : Rat := ((17310424341 : Rat) / 1116822052117)
theorem q11EdgeS000G014082P01LogK_exact : logRed q11EdgeS000G014082P01LogArgument = q11EdgeS000G014082P01LogK := by
  have hBridge1 : q11EdgeS000G014082P01LogArgument = N3.frac (25793566840587868136715791913830387818675249) (6251546281350971157331156744372969506250000) := rfl
  have hInt2 : (6251546281350971157331156744372969506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1857611657517006587810790630972716596862751 : Int) * 25793566840587868136715791913830387818675249 + (7664412658185700598248040237865411080152927 : Int) * 6251546281350971157331156744372969506250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G014082P01LogArgument.num = (25793566840587868136715791913830387818675249 : Int) ∧ q11EdgeS000G014082P01LogArgument.den = (6251546281350971157331156744372969506250000 : Nat) := N3.canonical hInt2 (-1857611657517006587810790630972716596862751) (7664412658185700598248040237865411080152927) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 25793566840587868136715791913830387818675249 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (25793566840587868136715791913830387818675249 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 25793566840587868136715791913830387818675249 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6251546281350971157331156744372969506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6251546281350971157331156744372969506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6251546281350971157331156744372969506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6251546281350971157331156744372969506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25793566840587868136715791913830387818675249 : Int) * 1 * (25006185125403884629324626977491878025000000 : Int) = (25793566840587868136715791913830387818675249 : Int) * 6251546281350971157331156744372969506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G014082P01LogArgument / pow2z (2 : Int)) = N3.frac (25793566840587868136715791913830387818675249) (25006185125403884629324626977491878025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25006185125403884629324626977491878025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25006185125403884629324626977491878024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (25793566840587868136715791913830387818675249 : Int) * 3 ≤ (4 : Int) * 25006185125403884629324626977491878025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22644039979851934107151132168476348643974253 rfl
  have hBridge42 : (q11EdgeS000G014082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25006185125403884629324626977491878025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25006185125403884629324626977491878024999999 rfl
  have hInt45 : (2 : Int) * 25006185125403884629324626977491878025000000 ≤ (25793566840587868136715791913830387818675249 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27368330270955835151498121786507407406025747 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G014082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G014082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G014082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 25793566840587868136715791913830387818675249 : Int) - (Nat.log2 6251546281350971157331156744372969506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G014082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G014082P01LogDown_exact : rdn (q11EdgeS000G014082P01LogArgument / pow2z q11EdgeS000G014082P01LogK) = q11EdgeS000G014082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G014082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G014082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G014082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P01LogArgument = N3.frac (25793566840587868136715791913830387818675249) (6251546281350971157331156744372969506250000) := rfl
  have hInt10 : (6251546281350971157331156744372969506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25793566840587868136715791913830387818675249 : Int) * 1 * (25006185125403884629324626977491878025000000 : Int) = (25793566840587868136715791913830387818675249 : Int) * 6251546281350971157331156744372969506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P01LogArgument / pow2z q11EdgeS000G014082P01LogK) = N3.frac (25793566840587868136715791913830387818675249) (25006185125403884629324626977491878025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25006185125403884629324626977491878025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1134132476458 : Int) * 25006185125403884629324626977491878025000000 ≤ (25793566840587868136715791913830387818675249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2313437648763915870608987610464924462116224 rfl
  have hInt18 : (25793566840587868136715791913830387818675249 : Int) * 1099511627776 < ((1134132476458 : Int)+1) * 25006185125403884629324626977491878025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22692747476639968758715639367026953562883775 rfl
  have hBridge19 : (rdn (q11EdgeS000G014082P01LogArgument / pow2z q11EdgeS000G014082P01LogK)) = N3.frac (1134132476458) 1099511627776 := root129_rdn_cert (1134132476458 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G014082P01LogDown = N3.frac (567066238229) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1134132476458 : Int) * 549755813888 = (567066238229 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G014082P01LogArgument / pow2z q11EdgeS000G014082P01LogK)) = q11EdgeS000G014082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G014082P01LogUp_exact : rup (q11EdgeS000G014082P01LogArgument / pow2z q11EdgeS000G014082P01LogK) = q11EdgeS000G014082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G014082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G014082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G014082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P01LogArgument = N3.frac (25793566840587868136715791913830387818675249) (6251546281350971157331156744372969506250000) := rfl
  have hInt10 : (6251546281350971157331156744372969506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25006185125403884629324626977491878025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25793566840587868136715791913830387818675249 : Int) * 1 * (25006185125403884629324626977491878025000000 : Int) = (25793566840587868136715791913830387818675249 : Int) * 6251546281350971157331156744372969506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P01LogArgument / pow2z q11EdgeS000G014082P01LogK) = N3.frac (25793566840587868136715791913830387818675249) (25006185125403884629324626977491878025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25006185125403884629324626977491878025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1134132476459 : Int)-1) * 25006185125403884629324626977491878025000000 < (25793566840587868136715791913830387818675249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2313437648763915870608987610464924462116223 rfl
  have hInt18 : (25793566840587868136715791913830387818675249 : Int) * 1099511627776 ≤ (1134132476459 : Int) * 25006185125403884629324626977491878025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22692747476639968758715639367026953562883776 rfl
  have hBridge19 : (rup (q11EdgeS000G014082P01LogArgument / pow2z q11EdgeS000G014082P01LogK)) = N3.frac (1134132476459) 1099511627776 := root129_rup_cert (1134132476459 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G014082P01LogUp = N3.frac (1134132476459) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1134132476459 : Int) * 1099511627776 = (1134132476459 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G014082P01LogArgument / pow2z q11EdgeS000G014082P01LogK)) = q11EdgeS000G014082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G014082P01LogY_exact : logCoordinate q11EdgeS000G014082P01LogDown = q11EdgeS000G014082P01LogY := by
  have hBridge1 : q11EdgeS000G014082P01LogDown = N3.frac (567066238229) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((567066238229 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (17310424341 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G014082P01LogDown - (1 : Rat)) = N3.frac (17310424341) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((567066238229 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1116822052117 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G014082P01LogDown + (1 : Rat)) = N3.frac (1116822052117) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1116822052117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1116822052117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17310424341 : Int) * 549755813888 * (1116822052117 : Int) = (17310424341 : Int) * 549755813888 * (1116822052117 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G014082P01LogDown - (1 : Rat)) / (q11EdgeS000G014082P01LogDown + (1 : Rat))) = N3.frac (17310424341) (1116822052117) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G014082P01LogDown = ((q11EdgeS000G014082P01LogDown - (1 : Rat)) / (q11EdgeS000G014082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G014082P01LogDown = N3.frac (17310424341) (1116822052117) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G014082P01LogY = N3.frac (17310424341) (1116822052117) := rfl
  have hInt23 : (1116822052117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1116822052117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17310424341 : Int) * 1116822052117 = (17310424341 : Int) * 1116822052117 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G014082P01LogDown = q11EdgeS000G014082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G014082P01LogH0 : Rat := ((166049387695346378047735778776372421127553879849060050571422906830209696621651249478798062633302177135224723711377831417204 : Rat) / 166036089542631749448464278173581229423707807212277910177529469879683839146572300228864086705666568717822140916345590809695)
def q11EdgeS000G014082P01LogH1 : Rat := ((133136502088508141280893634533377912270393177210958344418987709492291803110769494078081246480259767 : Rat) / 399351931916022521383815055772775888087583705750845361757562109243626784007294161797967628739333765)
def q11EdgeS000G014082P01LogH2 : Rat := ((21348683666673654391486141587913783734444677792941594691828407480901357984 : Rat) / 106725100792761073881267476117981686229521636379616893575087615573577217295)
def q11EdgeS000G014082P01LogH3 : Rat := ((17116295122070460004935292744401646505227995990535 : Rat) / 119791677869746343807340298098780074696930622739517)
def q11EdgeS000G014082P01LogH4 : Rat := ((13722903314160887073557108 : Rat) / 123481858113387879353987211)
def q11EdgeS000G014082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G014082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G014082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G014082P01LogP1 : Rat := ((299650790865485284281 : Rat) / 1247291496094827064181689)
def q11EdgeS000G014082P01LogP2 : Rat := ((89790596466310799085417241286963385686961 : Rat) / 1555736076230471997497925949334806164895202892721)
def q11EdgeS000G014082P01LogP3 : Rat := ((26905823243413679239882109817001811098918832509707687559960041 : Rat) / 1940456378050201343295772293054212476900393388720307155910683919519585769)
def q11EdgeS000G014082P01LogP4 : Rat := ((8062351213775865359677499351344863935115669673451218012824181314125533317885415521 : Rat) / 2420314738884984978083727610744096291439901246974820374288255207537132024286631283624046234783841)
def q11EdgeS000G014082P01LogP5 : Rat := ((2415889917443243270189067060092236881177821821581549209949613922095798686202711254896707583976494725401 : Rat) / 3018837991684213626335714148610567807703778312950507457773263088721524348119496367797528849193937613051311653024465287449)
def q11EdgeS000G014082P01LogP6 : Rat := ((723923324405819798064304416301841051434172986503530207549150050948637091052882240915589658774783202506067934625581516721681 : Rat) / 3765370955115705917567417947854163382891595369336765954503031724165458097464791476220156782416651822306564725989139529365309760009066793347321361)
theorem q11EdgeS000G014082P01LogH6_exact : hsum (q11EdgeS000G014082P01LogY ^ 2) 6 0 = q11EdgeS000G014082P01LogH6 := by
  have hBridge1 : q11EdgeS000G014082P01LogY = N3.frac (17310424341) (1116822052117) := rfl
  have hInt2 : (1116822052117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116822052117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247291496094827064181689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17310424341 : Int) * (17310424341 : Int) * (1247291496094827064181689 : Int) = (299650790865485284281 : Int) * 1116822052117 * 1116822052117 := rfl
  have hBridge6 : (q11EdgeS000G014082P01LogY * q11EdgeS000G014082P01LogY) = N3.frac (299650790865485284281) (1247291496094827064181689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P01LogY ^ 2) = (q11EdgeS000G014082P01LogY * q11EdgeS000G014082P01LogY) := pow_two q11EdgeS000G014082P01LogY
  have hBridge8 : (q11EdgeS000G014082P01LogY ^ 2) = N3.frac (299650790865485284281) (1247291496094827064181689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G014082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G014082P01LogH5_exact : hsum (q11EdgeS000G014082P01LogY ^ 2) 5 1 = q11EdgeS000G014082P01LogH5 := by
  have hBridge1 : q11EdgeS000G014082P01LogY = N3.frac (17310424341) (1116822052117) := rfl
  have hInt2 : (1116822052117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116822052117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247291496094827064181689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17310424341 : Int) * (17310424341 : Int) * (1247291496094827064181689 : Int) = (299650790865485284281 : Int) * 1116822052117 * 1116822052117 := rfl
  have hBridge6 : (q11EdgeS000G014082P01LogY * q11EdgeS000G014082P01LogY) = N3.frac (299650790865485284281) (1247291496094827064181689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P01LogY ^ 2) = (q11EdgeS000G014082P01LogY * q11EdgeS000G014082P01LogY) := pow_two q11EdgeS000G014082P01LogY
  have hBridge8 : (q11EdgeS000G014082P01LogY ^ 2) = N3.frac (299650790865485284281) (1247291496094827064181689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1247291496094827064181689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (299650790865485284281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1247291496094827064181689 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G014082P01LogY ^ 2) * q11EdgeS000G014082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G014082P01LogY ^ 2) * q11EdgeS000G014082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G014082P01LogY ^ 2) * q11EdgeS000G014082P01LogH6)) = q11EdgeS000G014082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082P01LogY ^ 2) 5 0 q11EdgeS000G014082P01LogH6 q11EdgeS000G014082P01LogH5 q11EdgeS000G014082P01LogH6_exact hBridge32
theorem q11EdgeS000G014082P01LogH4_exact : hsum (q11EdgeS000G014082P01LogY ^ 2) 4 2 = q11EdgeS000G014082P01LogH4 := by
  have hBridge1 : q11EdgeS000G014082P01LogY = N3.frac (17310424341) (1116822052117) := rfl
  have hInt2 : (1116822052117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116822052117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247291496094827064181689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17310424341 : Int) * (17310424341 : Int) * (1247291496094827064181689 : Int) = (299650790865485284281 : Int) * 1116822052117 * 1116822052117 := rfl
  have hBridge6 : (q11EdgeS000G014082P01LogY * q11EdgeS000G014082P01LogY) = N3.frac (299650790865485284281) (1247291496094827064181689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P01LogY ^ 2) = (q11EdgeS000G014082P01LogY * q11EdgeS000G014082P01LogY) := pow_two q11EdgeS000G014082P01LogY
  have hBridge8 : (q11EdgeS000G014082P01LogY ^ 2) = N3.frac (299650790865485284281) (1247291496094827064181689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P01LogH4 = N3.frac (13722903314160887073557108) (123481858113387879353987211) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1247291496094827064181689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13720206457043097705998579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (299650790865485284281 : Int) * (1 : Int) * (13720206457043097705998579 : Int) = (299650790865485284281 : Int) * 1247291496094827064181689 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G014082P01LogY ^ 2) * q11EdgeS000G014082P01LogH5) = N3.frac (299650790865485284281) (13720206457043097705998579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13720206457043097705998579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (123481858113387879353987211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13720206457043097705998579 + (299650790865485284281 : Int) * 9) * (123481858113387879353987211 : Int) = (13722903314160887073557108 : Int) * 9 * 13720206457043097705998579 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G014082P01LogY ^ 2) * q11EdgeS000G014082P01LogH5)) = N3.frac (13722903314160887073557108) (123481858113387879353987211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (123481858113387879353987211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (123481858113387879353987211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13722903314160887073557108 : Int) * 123481858113387879353987211 = (13722903314160887073557108 : Int) * 123481858113387879353987211 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G014082P01LogY ^ 2) * q11EdgeS000G014082P01LogH5)) = q11EdgeS000G014082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082P01LogY ^ 2) 4 1 q11EdgeS000G014082P01LogH5 q11EdgeS000G014082P01LogH4 q11EdgeS000G014082P01LogH5_exact hBridge32
theorem q11EdgeS000G014082P01LogH3_exact : hsum (q11EdgeS000G014082P01LogY ^ 2) 3 3 = q11EdgeS000G014082P01LogH3 := by
  have hBridge1 : q11EdgeS000G014082P01LogY = N3.frac (17310424341) (1116822052117) := rfl
  have hInt2 : (1116822052117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116822052117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247291496094827064181689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17310424341 : Int) * (17310424341 : Int) * (1247291496094827064181689 : Int) = (299650790865485284281 : Int) * 1116822052117 * 1116822052117 := rfl
  have hBridge6 : (q11EdgeS000G014082P01LogY * q11EdgeS000G014082P01LogY) = N3.frac (299650790865485284281) (1247291496094827064181689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P01LogY ^ 2) = (q11EdgeS000G014082P01LogY * q11EdgeS000G014082P01LogY) := pow_two q11EdgeS000G014082P01LogY
  have hBridge8 : (q11EdgeS000G014082P01LogY ^ 2) = N3.frac (299650790865485284281) (1247291496094827064181689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P01LogH3 = N3.frac (17116295122070460004935292744401646505227995990535) (119791677869746343807340298098780074696930622739517) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082P01LogH4 = N3.frac (13722903314160887073557108) (123481858113387879353987211) := rfl
  have hInt19 : (1247291496094827064181689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (123481858113387879353987211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17113096838535191972477185442682867813847231819931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (299650790865485284281 : Int) * (13722903314160887073557108 : Int) * (17113096838535191972477185442682867813847231819931 : Int) = (456897647895433208301043102682670197252024372 : Int) * 1247291496094827064181689 * 123481858113387879353987211 := rfl
  have hBridge23 : ((q11EdgeS000G014082P01LogY ^ 2) * q11EdgeS000G014082P01LogH4) = N3.frac (456897647895433208301043102682670197252024372) (17113096838535191972477185442682867813847231819931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17113096838535191972477185442682867813847231819931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (119791677869746343807340298098780074696930622739517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17113096838535191972477185442682867813847231819931 + (456897647895433208301043102682670197252024372 : Int) * 7) * (119791677869746343807340298098780074696930622739517 : Int) = (17116295122070460004935292744401646505227995990535 : Int) * 7 * 17113096838535191972477185442682867813847231819931 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G014082P01LogY ^ 2) * q11EdgeS000G014082P01LogH4)) = N3.frac (17116295122070460004935292744401646505227995990535) (119791677869746343807340298098780074696930622739517) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (119791677869746343807340298098780074696930622739517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (119791677869746343807340298098780074696930622739517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17116295122070460004935292744401646505227995990535 : Int) * 119791677869746343807340298098780074696930622739517 = (17116295122070460004935292744401646505227995990535 : Int) * 119791677869746343807340298098780074696930622739517 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G014082P01LogY ^ 2) * q11EdgeS000G014082P01LogH4)) = q11EdgeS000G014082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082P01LogY ^ 2) 3 2 q11EdgeS000G014082P01LogH4 q11EdgeS000G014082P01LogH3 q11EdgeS000G014082P01LogH4_exact hBridge32
theorem q11EdgeS000G014082P01LogH2_exact : hsum (q11EdgeS000G014082P01LogY ^ 2) 2 4 = q11EdgeS000G014082P01LogH2 := by
  have hBridge1 : q11EdgeS000G014082P01LogY = N3.frac (17310424341) (1116822052117) := rfl
  have hInt2 : (1116822052117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116822052117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247291496094827064181689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17310424341 : Int) * (17310424341 : Int) * (1247291496094827064181689 : Int) = (299650790865485284281 : Int) * 1116822052117 * 1116822052117 := rfl
  have hBridge6 : (q11EdgeS000G014082P01LogY * q11EdgeS000G014082P01LogY) = N3.frac (299650790865485284281) (1247291496094827064181689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P01LogY ^ 2) = (q11EdgeS000G014082P01LogY * q11EdgeS000G014082P01LogY) := pow_two q11EdgeS000G014082P01LogY
  have hBridge8 : (q11EdgeS000G014082P01LogY ^ 2) = N3.frac (299650790865485284281) (1247291496094827064181689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P01LogH2 = N3.frac (21348683666673654391486141587913783734444677792941594691828407480901357984) (106725100792761073881267476117981686229521636379616893575087615573577217295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082P01LogH3 = N3.frac (17116295122070460004935292744401646505227995990535) (119791677869746343807340298098780074696930622739517) := rfl
  have hInt19 : (1247291496094827064181689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (119791677869746343807340298098780074696930622739517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21345020158552214776253495223596337245904327275923378715017523114715443459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (299650790865485284281 : Int) * (17116295122070460004935292744401646505227995990535 : Int) * (21345020158552214776253495223596337245904327275923378715017523114715443459 : Int) = (732701624287923046529272863489297708070103403643195362176873237182905 : Int) * 1247291496094827064181689 * 119791677869746343807340298098780074696930622739517 := rfl
  have hBridge23 : ((q11EdgeS000G014082P01LogY ^ 2) * q11EdgeS000G014082P01LogH3) = N3.frac (732701624287923046529272863489297708070103403643195362176873237182905) (21345020158552214776253495223596337245904327275923378715017523114715443459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21345020158552214776253495223596337245904327275923378715017523114715443459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (106725100792761073881267476117981686229521636379616893575087615573577217295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21345020158552214776253495223596337245904327275923378715017523114715443459 + (732701624287923046529272863489297708070103403643195362176873237182905 : Int) * 5) * (106725100792761073881267476117981686229521636379616893575087615573577217295 : Int) = (21348683666673654391486141587913783734444677792941594691828407480901357984 : Int) * 5 * 21345020158552214776253495223596337245904327275923378715017523114715443459 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G014082P01LogY ^ 2) * q11EdgeS000G014082P01LogH3)) = N3.frac (21348683666673654391486141587913783734444677792941594691828407480901357984) (106725100792761073881267476117981686229521636379616893575087615573577217295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (106725100792761073881267476117981686229521636379616893575087615573577217295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (106725100792761073881267476117981686229521636379616893575087615573577217295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21348683666673654391486141587913783734444677792941594691828407480901357984 : Int) * 106725100792761073881267476117981686229521636379616893575087615573577217295 = (21348683666673654391486141587913783734444677792941594691828407480901357984 : Int) * 106725100792761073881267476117981686229521636379616893575087615573577217295 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G014082P01LogY ^ 2) * q11EdgeS000G014082P01LogH3)) = q11EdgeS000G014082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082P01LogY ^ 2) 2 3 q11EdgeS000G014082P01LogH3 q11EdgeS000G014082P01LogH2 q11EdgeS000G014082P01LogH3_exact hBridge32
theorem q11EdgeS000G014082P01LogH1_exact : hsum (q11EdgeS000G014082P01LogY ^ 2) 1 5 = q11EdgeS000G014082P01LogH1 := by
  have hBridge1 : q11EdgeS000G014082P01LogY = N3.frac (17310424341) (1116822052117) := rfl
  have hInt2 : (1116822052117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116822052117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247291496094827064181689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17310424341 : Int) * (17310424341 : Int) * (1247291496094827064181689 : Int) = (299650790865485284281 : Int) * 1116822052117 * 1116822052117 := rfl
  have hBridge6 : (q11EdgeS000G014082P01LogY * q11EdgeS000G014082P01LogY) = N3.frac (299650790865485284281) (1247291496094827064181689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P01LogY ^ 2) = (q11EdgeS000G014082P01LogY * q11EdgeS000G014082P01LogY) := pow_two q11EdgeS000G014082P01LogY
  have hBridge8 : (q11EdgeS000G014082P01LogY ^ 2) = N3.frac (299650790865485284281) (1247291496094827064181689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P01LogH1 = N3.frac (133136502088508141280893634533377912270393177210958344418987709492291803110769494078081246480259767) (399351931916022521383815055772775888087583705750845361757562109243626784007294161797967628739333765) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082P01LogH2 = N3.frac (21348683666673654391486141587913783734444677792941594691828407480901357984) (106725100792761073881267476117981686229521636379616893575087615573577217295) := rfl
  have hInt19 : (1247291496094827064181689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (106725100792761073881267476117981686229521636379616893575087615573577217295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (133117310638674173794605018590925296029194568583615120585854036414542261335764720599322542913111255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (299650790865485284281 : Int) * (21348683666673654391486141587913783734444677792941594691828407480901357984 : Int) * (133117310638674173794605018590925296029194568583615120585854036414542261335764720599322542913111255 : Int) = (6397149944655828762871980817538747066202875781074611044557692583180591668257826252901189049504 : Int) * 1247291496094827064181689 * 106725100792761073881267476117981686229521636379616893575087615573577217295 := rfl
  have hBridge23 : ((q11EdgeS000G014082P01LogY ^ 2) * q11EdgeS000G014082P01LogH2) = N3.frac (6397149944655828762871980817538747066202875781074611044557692583180591668257826252901189049504) (133117310638674173794605018590925296029194568583615120585854036414542261335764720599322542913111255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (133117310638674173794605018590925296029194568583615120585854036414542261335764720599322542913111255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (399351931916022521383815055772775888087583705750845361757562109243626784007294161797967628739333765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 133117310638674173794605018590925296029194568583615120585854036414542261335764720599322542913111255 + (6397149944655828762871980817538747066202875781074611044557692583180591668257826252901189049504 : Int) * 3) * (399351931916022521383815055772775888087583705750845361757562109243626784007294161797967628739333765 : Int) = (133136502088508141280893634533377912270393177210958344418987709492291803110769494078081246480259767 : Int) * 3 * 133117310638674173794605018590925296029194568583615120585854036414542261335764720599322542913111255 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G014082P01LogY ^ 2) * q11EdgeS000G014082P01LogH2)) = N3.frac (133136502088508141280893634533377912270393177210958344418987709492291803110769494078081246480259767) (399351931916022521383815055772775888087583705750845361757562109243626784007294161797967628739333765) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (399351931916022521383815055772775888087583705750845361757562109243626784007294161797967628739333765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (399351931916022521383815055772775888087583705750845361757562109243626784007294161797967628739333765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (133136502088508141280893634533377912270393177210958344418987709492291803110769494078081246480259767 : Int) * 399351931916022521383815055772775888087583705750845361757562109243626784007294161797967628739333765 = (133136502088508141280893634533377912270393177210958344418987709492291803110769494078081246480259767 : Int) * 399351931916022521383815055772775888087583705750845361757562109243626784007294161797967628739333765 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G014082P01LogY ^ 2) * q11EdgeS000G014082P01LogH2)) = q11EdgeS000G014082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082P01LogY ^ 2) 1 4 q11EdgeS000G014082P01LogH2 q11EdgeS000G014082P01LogH1 q11EdgeS000G014082P01LogH2_exact hBridge32
theorem q11EdgeS000G014082P01LogH0_exact : hsum (q11EdgeS000G014082P01LogY ^ 2) 0 6 = q11EdgeS000G014082P01LogH0 := by
  have hBridge1 : q11EdgeS000G014082P01LogY = N3.frac (17310424341) (1116822052117) := rfl
  have hInt2 : (1116822052117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116822052117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247291496094827064181689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17310424341 : Int) * (17310424341 : Int) * (1247291496094827064181689 : Int) = (299650790865485284281 : Int) * 1116822052117 * 1116822052117 := rfl
  have hBridge6 : (q11EdgeS000G014082P01LogY * q11EdgeS000G014082P01LogY) = N3.frac (299650790865485284281) (1247291496094827064181689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P01LogY ^ 2) = (q11EdgeS000G014082P01LogY * q11EdgeS000G014082P01LogY) := pow_two q11EdgeS000G014082P01LogY
  have hBridge8 : (q11EdgeS000G014082P01LogY ^ 2) = N3.frac (299650790865485284281) (1247291496094827064181689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P01LogH0 = N3.frac (166049387695346378047735778776372421127553879849060050571422906830209696621651249478798062633302177135224723711377831417204) (166036089542631749448464278173581229423707807212277910177529469879683839146572300228864086705666568717822140916345590809695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082P01LogH1 = N3.frac (133136502088508141280893634533377912270393177210958344418987709492291803110769494078081246480259767) (399351931916022521383815055772775888087583705750845361757562109243626784007294161797967628739333765) := rfl
  have hInt19 : (1247291496094827064181689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (399351931916022521383815055772775888087583705750845361757562109243626784007294161797967628739333765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (166036089542631749448464278173581229423707807212277910177529469879683839146572300228864086705666568717822140916345590809695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (299650790865485284281 : Int) * (133136502088508141280893634533377912270393177210958344418987709492291803110769494078081246480259767 : Int) * (166036089542631749448464278173581229423707807212277910177529469879683839146572300228864086705666568717822140916345590809695 : Int) = (13298152714628599271500602791191703846072636782140393893436950525857475078949249933975927635608417402582795032240607509 : Int) * 1247291496094827064181689 * 399351931916022521383815055772775888087583705750845361757562109243626784007294161797967628739333765 := rfl
  have hBridge23 : ((q11EdgeS000G014082P01LogY ^ 2) * q11EdgeS000G014082P01LogH1) = N3.frac (13298152714628599271500602791191703846072636782140393893436950525857475078949249933975927635608417402582795032240607509) (166036089542631749448464278173581229423707807212277910177529469879683839146572300228864086705666568717822140916345590809695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (166036089542631749448464278173581229423707807212277910177529469879683839146572300228864086705666568717822140916345590809695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (166036089542631749448464278173581229423707807212277910177529469879683839146572300228864086705666568717822140916345590809695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 166036089542631749448464278173581229423707807212277910177529469879683839146572300228864086705666568717822140916345590809695 + (13298152714628599271500602791191703846072636782140393893436950525857475078949249933975927635608417402582795032240607509 : Int) * 1) * (166036089542631749448464278173581229423707807212277910177529469879683839146572300228864086705666568717822140916345590809695 : Int) = (166049387695346378047735778776372421127553879849060050571422906830209696621651249478798062633302177135224723711377831417204 : Int) * 1 * 166036089542631749448464278173581229423707807212277910177529469879683839146572300228864086705666568717822140916345590809695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G014082P01LogY ^ 2) * q11EdgeS000G014082P01LogH1)) = N3.frac (166049387695346378047735778776372421127553879849060050571422906830209696621651249478798062633302177135224723711377831417204) (166036089542631749448464278173581229423707807212277910177529469879683839146572300228864086705666568717822140916345590809695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (166036089542631749448464278173581229423707807212277910177529469879683839146572300228864086705666568717822140916345590809695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (166036089542631749448464278173581229423707807212277910177529469879683839146572300228864086705666568717822140916345590809695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (166049387695346378047735778776372421127553879849060050571422906830209696621651249478798062633302177135224723711377831417204 : Int) * 166036089542631749448464278173581229423707807212277910177529469879683839146572300228864086705666568717822140916345590809695 = (166049387695346378047735778776372421127553879849060050571422906830209696621651249478798062633302177135224723711377831417204 : Int) * 166036089542631749448464278173581229423707807212277910177529469879683839146572300228864086705666568717822140916345590809695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G014082P01LogY ^ 2) * q11EdgeS000G014082P01LogH1)) = q11EdgeS000G014082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082P01LogY ^ 2) 0 5 q11EdgeS000G014082P01LogH1 q11EdgeS000G014082P01LogH0 q11EdgeS000G014082P01LogH1_exact hBridge32
theorem q11EdgeS000G014082P01LogP0_exact : (q11EdgeS000G014082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G014082P01LogP0 := by
  have hBridge1 : q11EdgeS000G014082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G014082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G014082P01LogP1_exact : (q11EdgeS000G014082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G014082P01LogP1 := by
  have hBridge1 : q11EdgeS000G014082P01LogP1 = N3.frac (299650790865485284281) (1247291496094827064181689) := rfl
  have hBridge2 : q11EdgeS000G014082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G014082P01LogY = N3.frac (17310424341) (1116822052117) := rfl
  have hInt4 : (1116822052117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116822052117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1247291496094827064181689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17310424341 : Int) * (17310424341 : Int) * (1247291496094827064181689 : Int) = (299650790865485284281 : Int) * 1116822052117 * 1116822052117 := rfl
  have hBridge8 : (q11EdgeS000G014082P01LogY * q11EdgeS000G014082P01LogY) = N3.frac (299650790865485284281) (1247291496094827064181689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P01LogY ^ 2) = (q11EdgeS000G014082P01LogY * q11EdgeS000G014082P01LogY) := pow_two q11EdgeS000G014082P01LogY
  have hBridge10 : (q11EdgeS000G014082P01LogY ^ 2) = N3.frac (299650790865485284281) (1247291496094827064181689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1247291496094827064181689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1247291496094827064181689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (299650790865485284281 : Int) * (1247291496094827064181689 : Int) = (299650790865485284281 : Int) * 1 * 1247291496094827064181689 := rfl
  have hBridge15 : (q11EdgeS000G014082P01LogP0 * (q11EdgeS000G014082P01LogY ^ 2)) = N3.frac (299650790865485284281) (1247291496094827064181689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1247291496094827064181689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1247291496094827064181689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (299650790865485284281 : Int) * 1247291496094827064181689 = (299650790865485284281 : Int) * 1247291496094827064181689 := rfl
  have hBridge19 : (q11EdgeS000G014082P01LogP0 * (q11EdgeS000G014082P01LogY ^ 2)) = q11EdgeS000G014082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P01LogY ^ 2) 0 q11EdgeS000G014082P01LogP0 q11EdgeS000G014082P01LogP1 q11EdgeS000G014082P01LogP0_exact hBridge19
theorem q11EdgeS000G014082P01LogP2_exact : (q11EdgeS000G014082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G014082P01LogP2 := by
  have hBridge1 : q11EdgeS000G014082P01LogP2 = N3.frac (89790596466310799085417241286963385686961) (1555736076230471997497925949334806164895202892721) := rfl
  have hBridge2 : q11EdgeS000G014082P01LogP1 = N3.frac (299650790865485284281) (1247291496094827064181689) := rfl
  have hBridge3 : q11EdgeS000G014082P01LogY = N3.frac (17310424341) (1116822052117) := rfl
  have hInt4 : (1116822052117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116822052117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1247291496094827064181689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17310424341 : Int) * (17310424341 : Int) * (1247291496094827064181689 : Int) = (299650790865485284281 : Int) * 1116822052117 * 1116822052117 := rfl
  have hBridge8 : (q11EdgeS000G014082P01LogY * q11EdgeS000G014082P01LogY) = N3.frac (299650790865485284281) (1247291496094827064181689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P01LogY ^ 2) = (q11EdgeS000G014082P01LogY * q11EdgeS000G014082P01LogY) := pow_two q11EdgeS000G014082P01LogY
  have hBridge10 : (q11EdgeS000G014082P01LogY ^ 2) = N3.frac (299650790865485284281) (1247291496094827064181689) := hBridge9.trans hBridge8
  have hInt11 : (1247291496094827064181689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1247291496094827064181689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1555736076230471997497925949334806164895202892721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (299650790865485284281 : Int) * (299650790865485284281 : Int) * (1555736076230471997497925949334806164895202892721 : Int) = (89790596466310799085417241286963385686961 : Int) * 1247291496094827064181689 * 1247291496094827064181689 := rfl
  have hBridge15 : (q11EdgeS000G014082P01LogP1 * (q11EdgeS000G014082P01LogY ^ 2)) = N3.frac (89790596466310799085417241286963385686961) (1555736076230471997497925949334806164895202892721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1555736076230471997497925949334806164895202892721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1555736076230471997497925949334806164895202892721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (89790596466310799085417241286963385686961 : Int) * 1555736076230471997497925949334806164895202892721 = (89790596466310799085417241286963385686961 : Int) * 1555736076230471997497925949334806164895202892721 := rfl
  have hBridge19 : (q11EdgeS000G014082P01LogP1 * (q11EdgeS000G014082P01LogY ^ 2)) = q11EdgeS000G014082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P01LogY ^ 2) 1 q11EdgeS000G014082P01LogP1 q11EdgeS000G014082P01LogP2 q11EdgeS000G014082P01LogP1_exact hBridge19
theorem q11EdgeS000G014082P01LogP3_exact : (q11EdgeS000G014082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G014082P01LogP3 := by
  have hBridge1 : q11EdgeS000G014082P01LogP3 = N3.frac (26905823243413679239882109817001811098918832509707687559960041) (1940456378050201343295772293054212476900393388720307155910683919519585769) := rfl
  have hBridge2 : q11EdgeS000G014082P01LogP2 = N3.frac (89790596466310799085417241286963385686961) (1555736076230471997497925949334806164895202892721) := rfl
  have hBridge3 : q11EdgeS000G014082P01LogY = N3.frac (17310424341) (1116822052117) := rfl
  have hInt4 : (1116822052117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116822052117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1247291496094827064181689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17310424341 : Int) * (17310424341 : Int) * (1247291496094827064181689 : Int) = (299650790865485284281 : Int) * 1116822052117 * 1116822052117 := rfl
  have hBridge8 : (q11EdgeS000G014082P01LogY * q11EdgeS000G014082P01LogY) = N3.frac (299650790865485284281) (1247291496094827064181689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P01LogY ^ 2) = (q11EdgeS000G014082P01LogY * q11EdgeS000G014082P01LogY) := pow_two q11EdgeS000G014082P01LogY
  have hBridge10 : (q11EdgeS000G014082P01LogY ^ 2) = N3.frac (299650790865485284281) (1247291496094827064181689) := hBridge9.trans hBridge8
  have hInt11 : (1555736076230471997497925949334806164895202892721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1247291496094827064181689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1940456378050201343295772293054212476900393388720307155910683919519585769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (89790596466310799085417241286963385686961 : Int) * (299650790865485284281 : Int) * (1940456378050201343295772293054212476900393388720307155910683919519585769 : Int) = (26905823243413679239882109817001811098918832509707687559960041 : Int) * 1555736076230471997497925949334806164895202892721 * 1247291496094827064181689 := rfl
  have hBridge15 : (q11EdgeS000G014082P01LogP2 * (q11EdgeS000G014082P01LogY ^ 2)) = N3.frac (26905823243413679239882109817001811098918832509707687559960041) (1940456378050201343295772293054212476900393388720307155910683919519585769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1940456378050201343295772293054212476900393388720307155910683919519585769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1940456378050201343295772293054212476900393388720307155910683919519585769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26905823243413679239882109817001811098918832509707687559960041 : Int) * 1940456378050201343295772293054212476900393388720307155910683919519585769 = (26905823243413679239882109817001811098918832509707687559960041 : Int) * 1940456378050201343295772293054212476900393388720307155910683919519585769 := rfl
  have hBridge19 : (q11EdgeS000G014082P01LogP2 * (q11EdgeS000G014082P01LogY ^ 2)) = q11EdgeS000G014082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P01LogY ^ 2) 2 q11EdgeS000G014082P01LogP2 q11EdgeS000G014082P01LogP3 q11EdgeS000G014082P01LogP2_exact hBridge19
theorem q11EdgeS000G014082P01LogP4_exact : (q11EdgeS000G014082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G014082P01LogP4 := by
  have hBridge1 : q11EdgeS000G014082P01LogP4 = N3.frac (8062351213775865359677499351344863935115669673451218012824181314125533317885415521) (2420314738884984978083727610744096291439901246974820374288255207537132024286631283624046234783841) := rfl
  have hBridge2 : q11EdgeS000G014082P01LogP3 = N3.frac (26905823243413679239882109817001811098918832509707687559960041) (1940456378050201343295772293054212476900393388720307155910683919519585769) := rfl
  have hBridge3 : q11EdgeS000G014082P01LogY = N3.frac (17310424341) (1116822052117) := rfl
  have hInt4 : (1116822052117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116822052117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1247291496094827064181689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17310424341 : Int) * (17310424341 : Int) * (1247291496094827064181689 : Int) = (299650790865485284281 : Int) * 1116822052117 * 1116822052117 := rfl
  have hBridge8 : (q11EdgeS000G014082P01LogY * q11EdgeS000G014082P01LogY) = N3.frac (299650790865485284281) (1247291496094827064181689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P01LogY ^ 2) = (q11EdgeS000G014082P01LogY * q11EdgeS000G014082P01LogY) := pow_two q11EdgeS000G014082P01LogY
  have hBridge10 : (q11EdgeS000G014082P01LogY ^ 2) = N3.frac (299650790865485284281) (1247291496094827064181689) := hBridge9.trans hBridge8
  have hInt11 : (1940456378050201343295772293054212476900393388720307155910683919519585769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1247291496094827064181689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2420314738884984978083727610744096291439901246974820374288255207537132024286631283624046234783841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26905823243413679239882109817001811098918832509707687559960041 : Int) * (299650790865485284281 : Int) * (2420314738884984978083727610744096291439901246974820374288255207537132024286631283624046234783841 : Int) = (8062351213775865359677499351344863935115669673451218012824181314125533317885415521 : Int) * 1940456378050201343295772293054212476900393388720307155910683919519585769 * 1247291496094827064181689 := rfl
  have hBridge15 : (q11EdgeS000G014082P01LogP3 * (q11EdgeS000G014082P01LogY ^ 2)) = N3.frac (8062351213775865359677499351344863935115669673451218012824181314125533317885415521) (2420314738884984978083727610744096291439901246974820374288255207537132024286631283624046234783841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2420314738884984978083727610744096291439901246974820374288255207537132024286631283624046234783841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2420314738884984978083727610744096291439901246974820374288255207537132024286631283624046234783841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8062351213775865359677499351344863935115669673451218012824181314125533317885415521 : Int) * 2420314738884984978083727610744096291439901246974820374288255207537132024286631283624046234783841 = (8062351213775865359677499351344863935115669673451218012824181314125533317885415521 : Int) * 2420314738884984978083727610744096291439901246974820374288255207537132024286631283624046234783841 := rfl
  have hBridge19 : (q11EdgeS000G014082P01LogP3 * (q11EdgeS000G014082P01LogY ^ 2)) = q11EdgeS000G014082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P01LogY ^ 2) 3 q11EdgeS000G014082P01LogP3 q11EdgeS000G014082P01LogP4 q11EdgeS000G014082P01LogP3_exact hBridge19
theorem q11EdgeS000G014082P01LogP5_exact : (q11EdgeS000G014082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G014082P01LogP5 := by
  have hBridge1 : q11EdgeS000G014082P01LogP5 = N3.frac (2415889917443243270189067060092236881177821821581549209949613922095798686202711254896707583976494725401) (3018837991684213626335714148610567807703778312950507457773263088721524348119496367797528849193937613051311653024465287449) := rfl
  have hBridge2 : q11EdgeS000G014082P01LogP4 = N3.frac (8062351213775865359677499351344863935115669673451218012824181314125533317885415521) (2420314738884984978083727610744096291439901246974820374288255207537132024286631283624046234783841) := rfl
  have hBridge3 : q11EdgeS000G014082P01LogY = N3.frac (17310424341) (1116822052117) := rfl
  have hInt4 : (1116822052117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116822052117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1247291496094827064181689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17310424341 : Int) * (17310424341 : Int) * (1247291496094827064181689 : Int) = (299650790865485284281 : Int) * 1116822052117 * 1116822052117 := rfl
  have hBridge8 : (q11EdgeS000G014082P01LogY * q11EdgeS000G014082P01LogY) = N3.frac (299650790865485284281) (1247291496094827064181689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P01LogY ^ 2) = (q11EdgeS000G014082P01LogY * q11EdgeS000G014082P01LogY) := pow_two q11EdgeS000G014082P01LogY
  have hBridge10 : (q11EdgeS000G014082P01LogY ^ 2) = N3.frac (299650790865485284281) (1247291496094827064181689) := hBridge9.trans hBridge8
  have hInt11 : (2420314738884984978083727610744096291439901246974820374288255207537132024286631283624046234783841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1247291496094827064181689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3018837991684213626335714148610567807703778312950507457773263088721524348119496367797528849193937613051311653024465287449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8062351213775865359677499351344863935115669673451218012824181314125533317885415521 : Int) * (299650790865485284281 : Int) * (3018837991684213626335714148610567807703778312950507457773263088721524348119496367797528849193937613051311653024465287449 : Int) = (2415889917443243270189067060092236881177821821581549209949613922095798686202711254896707583976494725401 : Int) * 2420314738884984978083727610744096291439901246974820374288255207537132024286631283624046234783841 * 1247291496094827064181689 := rfl
  have hBridge15 : (q11EdgeS000G014082P01LogP4 * (q11EdgeS000G014082P01LogY ^ 2)) = N3.frac (2415889917443243270189067060092236881177821821581549209949613922095798686202711254896707583976494725401) (3018837991684213626335714148610567807703778312950507457773263088721524348119496367797528849193937613051311653024465287449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3018837991684213626335714148610567807703778312950507457773263088721524348119496367797528849193937613051311653024465287449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3018837991684213626335714148610567807703778312950507457773263088721524348119496367797528849193937613051311653024465287449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2415889917443243270189067060092236881177821821581549209949613922095798686202711254896707583976494725401 : Int) * 3018837991684213626335714148610567807703778312950507457773263088721524348119496367797528849193937613051311653024465287449 = (2415889917443243270189067060092236881177821821581549209949613922095798686202711254896707583976494725401 : Int) * 3018837991684213626335714148610567807703778312950507457773263088721524348119496367797528849193937613051311653024465287449 := rfl
  have hBridge19 : (q11EdgeS000G014082P01LogP4 * (q11EdgeS000G014082P01LogY ^ 2)) = q11EdgeS000G014082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P01LogY ^ 2) 4 q11EdgeS000G014082P01LogP4 q11EdgeS000G014082P01LogP5 q11EdgeS000G014082P01LogP4_exact hBridge19
theorem q11EdgeS000G014082P01LogP6_exact : (q11EdgeS000G014082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G014082P01LogP6 := by
  have hBridge1 : q11EdgeS000G014082P01LogP6 = N3.frac (723923324405819798064304416301841051434172986503530207549150050948637091052882240915589658774783202506067934625581516721681) (3765370955115705917567417947854163382891595369336765954503031724165458097464791476220156782416651822306564725989139529365309760009066793347321361) := rfl
  have hBridge2 : q11EdgeS000G014082P01LogP5 = N3.frac (2415889917443243270189067060092236881177821821581549209949613922095798686202711254896707583976494725401) (3018837991684213626335714148610567807703778312950507457773263088721524348119496367797528849193937613051311653024465287449) := rfl
  have hBridge3 : q11EdgeS000G014082P01LogY = N3.frac (17310424341) (1116822052117) := rfl
  have hInt4 : (1116822052117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116822052117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1247291496094827064181689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17310424341 : Int) * (17310424341 : Int) * (1247291496094827064181689 : Int) = (299650790865485284281 : Int) * 1116822052117 * 1116822052117 := rfl
  have hBridge8 : (q11EdgeS000G014082P01LogY * q11EdgeS000G014082P01LogY) = N3.frac (299650790865485284281) (1247291496094827064181689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P01LogY ^ 2) = (q11EdgeS000G014082P01LogY * q11EdgeS000G014082P01LogY) := pow_two q11EdgeS000G014082P01LogY
  have hBridge10 : (q11EdgeS000G014082P01LogY ^ 2) = N3.frac (299650790865485284281) (1247291496094827064181689) := hBridge9.trans hBridge8
  have hInt11 : (3018837991684213626335714148610567807703778312950507457773263088721524348119496367797528849193937613051311653024465287449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1247291496094827064181689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3765370955115705917567417947854163382891595369336765954503031724165458097464791476220156782416651822306564725989139529365309760009066793347321361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2415889917443243270189067060092236881177821821581549209949613922095798686202711254896707583976494725401 : Int) * (299650790865485284281 : Int) * (3765370955115705917567417947854163382891595369336765954503031724165458097464791476220156782416651822306564725989139529365309760009066793347321361 : Int) = (723923324405819798064304416301841051434172986503530207549150050948637091052882240915589658774783202506067934625581516721681 : Int) * 3018837991684213626335714148610567807703778312950507457773263088721524348119496367797528849193937613051311653024465287449 * 1247291496094827064181689 := rfl
  have hBridge15 : (q11EdgeS000G014082P01LogP5 * (q11EdgeS000G014082P01LogY ^ 2)) = N3.frac (723923324405819798064304416301841051434172986503530207549150050948637091052882240915589658774783202506067934625581516721681) (3765370955115705917567417947854163382891595369336765954503031724165458097464791476220156782416651822306564725989139529365309760009066793347321361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3765370955115705917567417947854163382891595369336765954503031724165458097464791476220156782416651822306564725989139529365309760009066793347321361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3765370955115705917567417947854163382891595369336765954503031724165458097464791476220156782416651822306564725989139529365309760009066793347321361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (723923324405819798064304416301841051434172986503530207549150050948637091052882240915589658774783202506067934625581516721681 : Int) * 3765370955115705917567417947854163382891595369336765954503031724165458097464791476220156782416651822306564725989139529365309760009066793347321361 = (723923324405819798064304416301841051434172986503530207549150050948637091052882240915589658774783202506067934625581516721681 : Int) * 3765370955115705917567417947854163382891595369336765954503031724165458097464791476220156782416651822306564725989139529365309760009066793347321361 := rfl
  have hBridge19 : (q11EdgeS000G014082P01LogP5 * (q11EdgeS000G014082P01LogY ^ 2)) = q11EdgeS000G014082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P01LogY ^ 2) 5 q11EdgeS000G014082P01LogP5 q11EdgeS000G014082P01LogP6 q11EdgeS000G014082P01LogP5_exact hBridge19
def q11EdgeS000G014082P01LogPositive : QI := ⟨((389583433703 : Rat) / 274877906944), ((779166867407 : Rat) / 549755813888)⟩
theorem q11EdgeS000G014082P01LogPositive_exact : logPos q11EdgeS000G014082P01LogArgument q11EdgeS000G014082P01LogK = q11EdgeS000G014082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G014082P01LogArgument q11EdgeS000G014082P01LogK q11EdgeS000G014082P01LogDown q11EdgeS000G014082P01LogUp q11EdgeS000G014082P01LogY q11EdgeS000G014082P01LogH0 q11EdgeS000G014082P01LogP6 q11EdgeS000G014082P01LogPositive
    q11EdgeS000G014082P01LogDown_exact q11EdgeS000G014082P01LogUp_exact q11EdgeS000G014082P01LogY_exact q11EdgeS000G014082P01LogH0_exact q11EdgeS000G014082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082P01LogDown = N3.frac (567066238229) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G014082P01LogUp = N3.frac (1134132476459) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G014082P01LogY = N3.frac (17310424341) (1116822052117) := rfl
  have hBridge7 : q11EdgeS000G014082P01LogH0 = N3.frac (166049387695346378047735778776372421127553879849060050571422906830209696621651249478798062633302177135224723711377831417204) (166036089542631749448464278173581229423707807212277910177529469879683839146572300228864086705666568717822140916345590809695) := rfl
  have hBridge8 : q11EdgeS000G014082P01LogP6 = N3.frac (723923324405819798064304416301841051434172986503530207549150050948637091052882240915589658774783202506067934625581516721681) (3765370955115705917567417947854163382891595369336765954503031724165458097464791476220156782416651822306564725989139529365309760009066793347321361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (567066238229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 567066238228 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G014082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1116822052117 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1116822052116 rfl
  have hInt15 : (0 : Int) * 1116822052117 ≤ (17310424341 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17310424341 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G014082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1116822052117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (166036089542631749448464278173581229423707807212277910177529469879683839146572300228864086705666568717822140916345590809695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (185432766248483954375871658083988121379977134541810428682576662332271646322835814288109018070505555447800120929211433556448345518874315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17310424341 : Int) * (166049387695346378047735778776372421127553879849060050571422906830209696621651249478798062633302177135224723711377831417204 : Int) * (185432766248483954375871658083988121379977134541810428682576662332271646322835814288109018070505555447800120929211433556448345518874315 : Int) = (2874385362569669834983713484867108354367511347528158505382250045398637086533657256590849546831156564289887705838434671612162647762564 : Int) * 1116822052117 * 166036089542631749448464278173581229423707807212277910177529469879683839146572300228864086705666568717822140916345590809695 := rfl
  have hBridge21 : (q11EdgeS000G014082P01LogY * q11EdgeS000G014082P01LogH0) = N3.frac (2874385362569669834983713484867108354367511347528158505382250045398637086533657256590849546831156564289887705838434671612162647762564) (185432766248483954375871658083988121379977134541810428682576662332271646322835814288109018070505555447800120929211433556448345518874315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (185432766248483954375871658083988121379977134541810428682576662332271646322835814288109018070505555447800120929211433556448345518874315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (185432766248483954375871658083988121379977134541810428682576662332271646322835814288109018070505555447800120929211433556448345518874315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (2874385362569669834983713484867108354367511347528158505382250045398637086533657256590849546831156564289887705838434671612162647762564 : Int) * (185432766248483954375871658083988121379977134541810428682576662332271646322835814288109018070505555447800120929211433556448345518874315 : Int) = (5748770725139339669967426969734216708735022695056317010764500090797274173067314513181699093662313128579775411676869343224325295525128 : Int) * 1 * 185432766248483954375871658083988121379977134541810428682576662332271646322835814288109018070505555447800120929211433556448345518874315 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G014082P01LogY * q11EdgeS000G014082P01LogH0)) = N3.frac (5748770725139339669967426969734216708735022695056317010764500090797274173067314513181699093662313128579775411676869343224325295525128) (185432766248483954375871658083988121379977134541810428682576662332271646322835814288109018070505555447800120929211433556448345518874315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1116822052117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3765370955115705917567417947854163382891595369336765954503031724165458097464791476220156782416651822306564725989139529365309760009066793347321361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4205249317074070982034724153219503645923190349734701490564216147080419611658003011627685304218040950700705253559876611840808828724694756672276205917089371237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17310424341 : Int) * (723923324405819798064304416301841051434172986503530207549150050948637091052882240915589658774783202506067934625581516721681 : Int) * (4205249317074070982034724153219503645923190349734701490564216147080419611658003011627685304218040950700705253559876611840808828724694756672276205917089371237 : Int) = (12531419935812142394472039851185186539859141024775373787187588995802677641737246061351849355622891385658970575742263008338685304837221 : Int) * 1116822052117 * 3765370955115705917567417947854163382891595369336765954503031724165458097464791476220156782416651822306564725989139529365309760009066793347321361 := rfl
  have hBridge31 : (q11EdgeS000G014082P01LogY * q11EdgeS000G014082P01LogP6) = N3.frac (12531419935812142394472039851185186539859141024775373787187588995802677641737246061351849355622891385658970575742263008338685304837221) (4205249317074070982034724153219503645923190349734701490564216147080419611658003011627685304218040950700705253559876611840808828724694756672276205917089371237) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1116822052117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1116822052117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1247291496094827064181689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (17310424341 : Int) * (17310424341 : Int) * (1247291496094827064181689 : Int) = (299650790865485284281 : Int) * 1116822052117 * 1116822052117 := rfl
  have hBridge36 : (q11EdgeS000G014082P01LogY * q11EdgeS000G014082P01LogY) = N3.frac (299650790865485284281) (1247291496094827064181689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G014082P01LogY ^ 2) = (q11EdgeS000G014082P01LogY * q11EdgeS000G014082P01LogY) := pow_two q11EdgeS000G014082P01LogY
  have hBridge38 : (q11EdgeS000G014082P01LogY ^ 2) = N3.frac (299650790865485284281) (1247291496094827064181689) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1247291496094827064181689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1247291496094827064181689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1247291496094827064181689 - (299650790865485284281 : Int) * 1) * (1247291496094827064181689 : Int) = (1246991845303961578897408 : Int) * 1 * 1247291496094827064181689 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G014082P01LogY ^ 2)) = N3.frac (1246991845303961578897408) (1247291496094827064181689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4205249317074070982034724153219503645923190349734701490564216147080419611658003011627685304218040950700705253559876611840808828724694756672276205917089371237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1247291496094827064181689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4204239042982094020513948966739108277871442761924625737340667577268561815653903727680595111528910343054669010346119105730614156146918722352593407754018750464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1246991845303961578897408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (12531419935812142394472039851185186539859141024775373787187588995802677641737246061351849355622891385658970575742263008338685304837221 : Int) * 1247291496094827064181689 * (4204239042982094020513948966739108277871442761924625737340667577268561815653903727680595111528910343054669010346119105730614156146918722352593407754018750464 : Int) = (12531419935812142394472039851185186539859141024775373787187588995802677641737246061351849355622891385658970575742263008338685304837221 : Int) * 4205249317074070982034724153219503645923190349734701490564216147080419611658003011627685304218040950700705253559876611840808828724694756672276205917089371237 * (1246991845303961578897408 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G014082P01LogY * q11EdgeS000G014082P01LogP6) / ((1 : Rat) - (q11EdgeS000G014082P01LogY ^ 2))) = N3.frac (12531419935812142394472039851185186539859141024775373787187588995802677641737246061351849355622891385658970575742263008338685304837221) (4204239042982094020513948966739108277871442761924625737340667577268561815653903727680595111528910343054669010346119105730614156146918722352593407754018750464) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4204239042982094020513948966739108277871442761924625737340667577268561815653903727680595111528910343054669010346119105730614156146918722352593407754018750464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2102119521491047010256974483369554138935721380962312868670333788634280907826951863840297555764455171527334505173059552865307078073459361176296703877009375232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (12531419935812142394472039851185186539859141024775373787187588995802677641737246061351849355622891385658970575742263008338685304837221 : Int) * (2102119521491047010256974483369554138935721380962312868670333788634280907826951863840297555764455171527334505173059552865307078073459361176296703877009375232 : Int) = (12531419935812142394472039851185186539859141024775373787187588995802677641737246061351849355622891385658970575742263008338685304837221 : Int) * 1 * 4204239042982094020513948966739108277871442761924625737340667577268561815653903727680595111528910343054669010346119105730614156146918722352593407754018750464 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G014082P01LogY * q11EdgeS000G014082P01LogP6) / ((1 : Rat) - (q11EdgeS000G014082P01LogY ^ 2)))) = N3.frac (12531419935812142394472039851185186539859141024775373787187588995802677641737246061351849355622891385658970575742263008338685304837221) (2102119521491047010256974483369554138935721380962312868670333788634280907826951863840297555764455171527334505173059552865307078073459361176296703877009375232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G014082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G014082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G014082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G014082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1134132476459 : Int) * 549755813888 - (567066238229 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G014082P01LogUp - q11EdgeS000G014082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1134132476458 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (567066238229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1134132476458 : Int) = (1 : Int) * 1099511627776 * (567066238229 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G014082P01LogUp - q11EdgeS000G014082P01LogDown) / q11EdgeS000G014082P01LogDown) = N3.frac (1) (1134132476458) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (185432766248483954375871658083988121379977134541810428682576662332271646322835814288109018070505555447800120929211433556448345518874315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2102119521491047010256974483369554138935721380962312868670333788634280907826951863840297555764455171527334505173059552865307078073459361176296703877009375232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (115616573682007585564133596585325477641464675952927207776868358374885449930482352511216365567045034434003397784518275407591889294040264864696318713235515637760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((5748770725139339669967426969734216708735022695056317010764500090797274173067314513181699093662313128579775411676869343224325295525128 : Int) * 2102119521491047010256974483369554138935721380962312868670333788634280907826951863840297555764455171527334505173059552865307078073459361176296703877009375232 - (12531419935812142394472039851185186539859141024775373787187588995802677641737246061351849355622891385658970575742263008338685304837221 : Int) * 185432766248483954375871658083988121379977134541810428682576662332271646322835814288109018070505555447800120929211433556448345518874315) * (115616573682007585564133596585325477641464675952927207776868358374885449930482352511216365567045034434003397784518275407591889294040264864696318713235515637760 : Int) = (3584335107385449241732772592782916781229110547838913294023167243699277460451750216212285859626604098992398192400994930595118543346061724013816152477532986957 : Int) * 185432766248483954375871658083988121379977134541810428682576662332271646322835814288109018070505555447800120929211433556448345518874315 * 2102119521491047010256974483369554138935721380962312868670333788634280907826951863840297555764455171527334505173059552865307078073459361176296703877009375232 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G014082P01LogY * q11EdgeS000G014082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G014082P01LogY * q11EdgeS000G014082P01LogP6) / ((1 : Rat) - (q11EdgeS000G014082P01LogY ^ 2))))) = N3.frac (3584335107385449241732772592782916781229110547838913294023167243699277460451750216212285859626604098992398192400994930595118543346061724013816152477532986957) (115616573682007585564133596585325477641464675952927207776868358374885449930482352511216365567045034434003397784518275407591889294040264864696318713235515637760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G014082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (115616573682007585564133596585325477641464675952927207776868358374885449930482352511216365567045034434003397784518275407591889294040264864696318713235515637760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (11026055687142141872800216349155948413988559336941452768027149045456452363060221911546360546783927386665668276264026203879536561397577749700195189784576000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((3584335107385449241732772592782916781229110547838913294023167243699277460451750216212285859626604098992398192400994930595118543346061724013816152477532986957 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 115616573682007585564133596585325477641464675952927207776868358374885449930482352511216365567045034434003397784518275407591889294040264864696318713235515637760) * (11026055687142141872800216349155948413988559336941452768027149045456452363060221911546360546783927386665668276264026203879536561397577749700195189784576000000000000000000000 : Int) = (15627187657809726222488291621631113402832789554578402867957958249307112273802373949866654798395306278400758141609008743479661167546175670821233511432305651714564059024632509 : Int) * 115616573682007585564133596585325477641464675952927207776868358374885449930482352511216365567045034434003397784518275407591889294040264864696318713235515637760 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G014082P01LogY * q11EdgeS000G014082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G014082P01LogY * q11EdgeS000G014082P01LogP6) / ((1 : Rat) - (q11EdgeS000G014082P01LogY ^ 2))))) + ((q11EdgeS000G014082P01LogK : Rat) * L2.lo)) = N3.frac (15627187657809726222488291621631113402832789554578402867957958249307112273802373949866654798395306278400758141609008743479661167546175670821233511432305651714564059024632509) (11026055687142141872800216349155948413988559336941452768027149045456452363060221911546360546783927386665668276264026203879536561397577749700195189784576000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (185432766248483954375871658083988121379977134541810428682576662332271646322835814288109018070505555447800120929211433556448345518874315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2102119521491047010256974483369554138935721380962312868670333788634280907826951863840297555764455171527334505173059552865307078073459361176296703877009375232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (115616573682007585564133596585325477641464675952927207776868358374885449930482352511216365567045034434003397784518275407591889294040264864696318713235515637760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((5748770725139339669967426969734216708735022695056317010764500090797274173067314513181699093662313128579775411676869343224325295525128 : Int) * 2102119521491047010256974483369554138935721380962312868670333788634280907826951863840297555764455171527334505173059552865307078073459361176296703877009375232 + (12531419935812142394472039851185186539859141024775373787187588995802677641737246061351849355622891385658970575742263008338685304837221 : Int) * 185432766248483954375871658083988121379977134541810428682576662332271646322835814288109018070505555447800120929211433556448345518874315) * (115616573682007585564133596585325477641464675952927207776868358374885449930482352511216365567045034434003397784518275407591889294040264864696318713235515637760 : Int) = (3584335107385449241734151048975856116892502472222543664542551749212002751568340851001824154167195196059146895830113448647541030109393372944733407861065081267 : Int) * 185432766248483954375871658083988121379977134541810428682576662332271646322835814288109018070505555447800120929211433556448345518874315 * 2102119521491047010256974483369554138935721380962312868670333788634280907826951863840297555764455171527334505173059552865307078073459361176296703877009375232 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G014082P01LogY * q11EdgeS000G014082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G014082P01LogY * q11EdgeS000G014082P01LogP6) / ((1 : Rat) - (q11EdgeS000G014082P01LogY ^ 2))))) = N3.frac (3584335107385449241734151048975856116892502472222543664542551749212002751568340851001824154167195196059146895830113448647541030109393372944733407861065081267) (115616573682007585564133596585325477641464675952927207776868358374885449930482352511216365567045034434003397784518275407591889294040264864696318713235515637760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (115616573682007585564133596585325477641464675952927207776868358374885449930482352511216365567045034434003397784518275407591889294040264864696318713235515637760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1134132476458 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (115616573682007585564133596585325477641464675952927207776868358374885449930482352511216365567045034434003397784518275407591889294040264864696318713235515637760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((3584335107385449241734151048975856116892502472222543664542551749212002751568340851001824154167195196059146895830113448647541030109393372944733407861065081267 : Int) * 1134132476458 + (1 : Int) * 115616573682007585564133596585325477641464675952927207776868358374885449930482352511216365567045034434003397784518275407591889294040264864696318713235515637760) * (115616573682007585564133596585325477641464675952927207776868358374885449930482352511216365567045034434003397784518275407591889294040264864696318713235515637760 : Int) = (3584335107487391983064589601759872099351897416552717127849414819397398864173773402213940439651349788608970176832944316428124484598253867526093194569468567987 : Int) * 115616573682007585564133596585325477641464675952927207776868358374885449930482352511216365567045034434003397784518275407591889294040264864696318713235515637760 * 1134132476458 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G014082P01LogY * q11EdgeS000G014082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G014082P01LogY * q11EdgeS000G014082P01LogP6) / ((1 : Rat) - (q11EdgeS000G014082P01LogY ^ 2))))) + ((q11EdgeS000G014082P01LogUp - q11EdgeS000G014082P01LogDown) / q11EdgeS000G014082P01LogDown)) = N3.frac (3584335107487391983064589601759872099351897416552717127849414819397398864173773402213940439651349788608970176832944316428124484598253867526093194569468567987) (115616573682007585564133596585325477641464675952927207776868358374885449930482352511216365567045034434003397784518275407591889294040264864696318713235515637760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G014082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (115616573682007585564133596585325477641464675952927207776868358374885449930482352511216365567045034434003397784518275407591889294040264864696318713235515637760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (11026055687142141872800216349155948413988559336941452768027149045456452363060221911546360546783927386665668276264026203879536561397577749700195189784576000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((3584335107487391983064589601759872099351897416552717127849414819397398864173773402213940439651349788608970176832944316428124484598253867526093194569468567987 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 115616573682007585564133596585325477641464675952927207776868358374885449930482352511216365567045034434003397784518275407591889294040264864696318713235515637760) * (11026055687142141872800216349155948413988559336941452768027149045456452363060221911546360546783927386665668276264026203879536561397577749700195189784576000000000000000000000 : Int) = (15627187657819448239925563708379329124845409914178894848425676080690242902319120461588401765700080600399259415295040033028631651022931642188827354957240049484434114931545411 : Int) * 115616573682007585564133596585325477641464675952927207776868358374885449930482352511216365567045034434003397784518275407591889294040264864696318713235515637760 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G014082P01LogY * q11EdgeS000G014082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G014082P01LogY * q11EdgeS000G014082P01LogP6) / ((1 : Rat) - (q11EdgeS000G014082P01LogY ^ 2))))) + ((q11EdgeS000G014082P01LogUp - q11EdgeS000G014082P01LogDown) / q11EdgeS000G014082P01LogDown)) + ((q11EdgeS000G014082P01LogK : Rat) * L2.hi)) = N3.frac (15627187657819448239925563708379329124845409914178894848425676080690242902319120461588401765700080600399259415295040033028631651022931642188827354957240049484434114931545411) (11026055687142141872800216349155948413988559336941452768027149045456452363060221911546360546783927386665668276264026203879536561397577749700195189784576000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (11026055687142141872800216349155948413988559336941452768027149045456452363060221911546360546783927386665668276264026203879536561397577749700195189784576000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1558333734812 : Int) * 11026055687142141872800216349155948413988559336941452768027149045456452363060221911546360546783927386665668276264026203879536561397577749700195189784576000000000000000000000 ≤ (15627187657809726222488291621631113402832789554578402867957958249307112273802373949866654798395306278400758141609008743479661167546175670821233511432305651714564059024632509 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10082006415079677899195673959131235726101317781918834810376070071038185457386298371780299246368521824619754797305903215240994367847521476739224557585141864399432850796969984 rfl
  have hInt114 : (15627187657809726222488291621631113402832789554578402867957958249307112273802373949866654798395306278400758141609008743479661167546175670821233511432305651714564059024632509 : Int) * 1099511627776 < ((1558333734812 : Int)+1) * 11026055687142141872800216349155948413988559336941452768027149045456452363060221911546360546783927386665668276264026203879536561397577749700195189784576000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 944049272062463973604542390024712687887241555022617957651078974418266905673923539766061300415405562045913478958122988638542193550056272960970632199434135600567149203030015 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G014082P01LogY * q11EdgeS000G014082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G014082P01LogY * q11EdgeS000G014082P01LogP6) / ((1 : Rat) - (q11EdgeS000G014082P01LogY ^ 2))))) + ((q11EdgeS000G014082P01LogK : Rat) * L2.lo))) = N3.frac (1558333734812) 1099511627776 := root129_rdn_cert (1558333734812 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (11026055687142141872800216349155948413988559336941452768027149045456452363060221911546360546783927386665668276264026203879536561397577749700195189784576000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1558333734814 : Int)-1) * 11026055687142141872800216349155948413988559336941452768027149045456452363060221911546360546783927386665668276264026203879536561397577749700195189784576000000000000000000000 < (15627187657819448239925563708379329124845409914178894848425676080690242902319120461588401765700080600399259415295040033028631651022931642188827354957240049484434114931545411 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9745421945659224099934404783666613711568164939471812646275575892871654673073948859897804976483495300891625246298790163867127744761099477575886703364655282609361659872935935 rfl
  have hInt118 : (15627187657819448239925563708379329124845409914178894848425676080690242902319120461588401765700080600399259415295040033028631651022931642188827354957240049484434114931545411 : Int) * 1099511627776 ≤ (1558333734814 : Int) * 11026055687142141872800216349155948413988559336941452768027149045456452363060221911546360546783927386665668276264026203879536561397577749700195189784576000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1280633741482917772865811565489334702420394397469640121751573152584797689986273051648555570300432085774043029965236040012408816636478272124308486419920717390638340127064064 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G014082P01LogY * q11EdgeS000G014082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G014082P01LogY * q11EdgeS000G014082P01LogP6) / ((1 : Rat) - (q11EdgeS000G014082P01LogY ^ 2))))) + ((q11EdgeS000G014082P01LogUp - q11EdgeS000G014082P01LogDown) / q11EdgeS000G014082P01LogDown)) + ((q11EdgeS000G014082P01LogK : Rat) * L2.hi))) = N3.frac (1558333734814) 1099511627776 := root129_rup_cert (1558333734814 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G014082P01LogPositive.lo = N3.frac (389583433703) (274877906944) := rfl
  have hBridge121 : q11EdgeS000G014082P01LogPositive.hi = N3.frac (779166867407) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1558333734812 : Int) * 274877906944 = (389583433703 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G014082P01LogY * q11EdgeS000G014082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G014082P01LogY * q11EdgeS000G014082P01LogP6) / ((1 : Rat) - (q11EdgeS000G014082P01LogY ^ 2))))) + ((q11EdgeS000G014082P01LogK : Rat) * L2.lo))) = q11EdgeS000G014082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1558333734814 : Int) * 549755813888 = (779166867407 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G014082P01LogY * q11EdgeS000G014082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G014082P01LogY * q11EdgeS000G014082P01LogP6) / ((1 : Rat) - (q11EdgeS000G014082P01LogY ^ 2))))) + ((q11EdgeS000G014082P01LogUp - q11EdgeS000G014082P01LogDown) / q11EdgeS000G014082P01LogDown)) + ((q11EdgeS000G014082P01LogK : Rat) * L2.hi))) = q11EdgeS000G014082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G014082P01LogValue : QI := ⟨((389583433703 : Rat) / 274877906944), ((779166867407 : Rat) / 549755813888)⟩
theorem q11EdgeS000G014082P01LogValue_exact : logI q11EdgeS000G014082P01LogArgument = q11EdgeS000G014082P01LogValue := by
  refine q11LogI082_exact q11EdgeS000G014082P01LogArgument q11EdgeS000G014082P01LogK q11EdgeS000G014082P01LogPositive q11EdgeS000G014082P01LogValue q11EdgeS000G014082P01LogK_exact q11EdgeS000G014082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082P01LogArgument = N3.frac (25793566840587868136715791913830387818675249) (6251546281350971157331156744372969506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6251546281350971157331156744372969506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6251546281350971157331156744372969506249999 rfl
  have hInt7 : (0 : Int) * 6251546281350971157331156744372969506250000 < (25793566840587868136715791913830387818675249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25793566840587868136715791913830387818675248 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G014082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G014082P01LogPositive.lo = N3.frac (389583433703) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G014082P01LogPositive.hi = N3.frac (779166867407) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G014082P01LogValue.lo = N3.frac (389583433703) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G014082P01LogValue.hi = N3.frac (779166867407) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (389583433703 : Int) * 274877906944 = (389583433703 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G014082P01LogPositive.lo = q11EdgeS000G014082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (779166867407 : Int) * 549755813888 = (779166867407 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G014082P01LogPositive.hi = q11EdgeS000G014082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G014082P01AtanMagnitude : Rat := ((5078337588651618316807 : Rat) / 63672413775000000000)
def q11EdgeS000G014082P01AtanReduced : Rat := ((63672413775000000000 : Rat) / 5078337588651618316807)
def q11EdgeS000G014082P01AtanRatio : Rat := ((63672413775000000000 : Rat) / 5078337588651618316807)
def q11EdgeS000G014082P01AtanDown : Rat := ((6892861895 : Rat) / 549755813888)
def q11EdgeS000G014082P01AtanUp : Rat := ((13785723791 : Rat) / 1099511627776)
def q11EdgeS000G014082P01AtanIndex : Nat := 0
theorem q11EdgeS000G014082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G014082P01AtanArgument = q11EdgeS000G014082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G014082P01AtanArgument = N3.frac (5078337588651618316807) (63672413775000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (63672413775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63672413774999999999 rfl
  have hInt5 : (0 : Int) * 63672413775000000000 ≤ (5078337588651618316807 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5078337588651618316807 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G014082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G014082P01AtanMagnitude = N3.frac (5078337588651618316807) (63672413775000000000) := rfl
  have hInt8 : (63672413775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (63672413775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5078337588651618316807 : Int) * 63672413775000000000 = (5078337588651618316807 : Int) * 63672413775000000000 := rfl
  have hBridge11 : q11EdgeS000G014082P01AtanArgument = q11EdgeS000G014082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G014082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G014082P01AtanMagnitude = q11EdgeS000G014082P01AtanReduced := by
  have hBridge1 : q11EdgeS000G014082P01AtanMagnitude = N3.frac (5078337588651618316807) (63672413775000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (63672413775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63672413774999999999 rfl
  have hInt5 : (1 : Int) * 63672413775000000000 < (5078337588651618316807 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5014665174876618316806 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G014082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (63672413775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5078337588651618316807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5078337588651618316807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 63672413775000000000 * (5078337588651618316807 : Int) = (63672413775000000000 : Int) * 1 * (5078337588651618316807 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G014082P01AtanMagnitude) = N3.frac (63672413775000000000) (5078337588651618316807) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G014082P01AtanReduced = N3.frac (63672413775000000000) (5078337588651618316807) := rfl
  have hInt14 : (5078337588651618316807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5078337588651618316807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (63672413775000000000 : Int) * 5078337588651618316807 = (63672413775000000000 : Int) * 5078337588651618316807 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G014082P01AtanMagnitude) = q11EdgeS000G014082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G014082P01AtanIndex_exact : atIdx q11EdgeS000G014082P01AtanReduced = q11EdgeS000G014082P01AtanIndex := by
  have hBridge1 : q11EdgeS000G014082P01AtanReduced = N3.frac (63672413775000000000) (5078337588651618316807) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5078337588651618316807 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5078337588651618316806 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (63672413775000000000 : Int) * 8 < (1 : Int) * 5078337588651618316807 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4568958278451618316806 rfl
  have hBridge13 : q11EdgeS000G014082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G014082P01AtanIndex]
theorem q11EdgeS000G014082P01AtanRatio_exact : (q11EdgeS000G014082P01AtanReduced - (q11EdgeS000G014082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G014082P01AtanReduced * ((q11EdgeS000G014082P01AtanIndex : Rat) / 4)) = q11EdgeS000G014082P01AtanRatio := by
  have hBridge1 : q11EdgeS000G014082P01AtanReduced = N3.frac (63672413775000000000) (5078337588651618316807) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G014082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G014082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G014082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G014082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5078337588651618316807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5078337588651618316807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((63672413775000000000 : Int) * 1 - (0 : Int) * 5078337588651618316807) * (5078337588651618316807 : Int) = (63672413775000000000 : Int) * 5078337588651618316807 * 1 := rfl
  have hBridge16 : (q11EdgeS000G014082P01AtanReduced - ((q11EdgeS000G014082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (63672413775000000000) (5078337588651618316807) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5078337588651618316807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (63672413775000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5078337588651618316807 * 1 := rfl
  have hBridge22 : (q11EdgeS000G014082P01AtanReduced * ((q11EdgeS000G014082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G014082P01AtanReduced * ((q11EdgeS000G014082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5078337588651618316807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5078337588651618316807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (63672413775000000000 : Int) * 1 * (5078337588651618316807 : Int) = (63672413775000000000 : Int) * 5078337588651618316807 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G014082P01AtanReduced - ((q11EdgeS000G014082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G014082P01AtanReduced * ((q11EdgeS000G014082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (63672413775000000000) (5078337588651618316807) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G014082P01AtanRatio = N3.frac (63672413775000000000) (5078337588651618316807) := rfl
  have hInt35 : (5078337588651618316807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5078337588651618316807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (63672413775000000000 : Int) * 5078337588651618316807 = (63672413775000000000 : Int) * 5078337588651618316807 := rfl
  have hBridge38 : ((q11EdgeS000G014082P01AtanReduced - ((q11EdgeS000G014082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G014082P01AtanReduced * ((q11EdgeS000G014082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G014082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G014082P01AtanDown_exact : rdn q11EdgeS000G014082P01AtanRatio = q11EdgeS000G014082P01AtanDown := by
  have hBridge1 : q11EdgeS000G014082P01AtanRatio = N3.frac (63672413775000000000) (5078337588651618316807) := rfl
  have hInt2 : 0 < (5078337588651618316807 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (13785723790 : Int) * 5078337588651618316807 ≤ (63672413775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4651406362393983261470 rfl
  have hInt4 : (63672413775000000000 : Int) * 1099511627776 < ((13785723790 : Int)+1) * 5078337588651618316807 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 426931226257635055336 rfl
  have hBridge5 : (rdn q11EdgeS000G014082P01AtanRatio) = N3.frac (13785723790) 1099511627776 := root129_rdn_cert (13785723790 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G014082P01AtanDown = N3.frac (6892861895) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13785723790 : Int) * 549755813888 = (6892861895 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G014082P01AtanRatio) = q11EdgeS000G014082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G014082P01AtanUp_exact : rup q11EdgeS000G014082P01AtanRatio = q11EdgeS000G014082P01AtanUp := by
  have hBridge1 : q11EdgeS000G014082P01AtanRatio = N3.frac (63672413775000000000) (5078337588651618316807) := rfl
  have hInt2 : 0 < (5078337588651618316807 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((13785723791 : Int)-1) * 5078337588651618316807 < (63672413775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4651406362393983261469 rfl
  have hInt4 : (63672413775000000000 : Int) * 1099511627776 ≤ (13785723791 : Int) * 5078337588651618316807 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 426931226257635055337 rfl
  have hBridge5 : (rup q11EdgeS000G014082P01AtanRatio) = N3.frac (13785723791) 1099511627776 := root129_rup_cert (13785723791 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G014082P01AtanUp = N3.frac (13785723791) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13785723791 : Int) * 1099511627776 = (13785723791 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G014082P01AtanRatio) = q11EdgeS000G014082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G014082P01AtanH0 : Rat := ((1747466213965681284170070688397333633744720534623545393651201089648781899225077148658072157698331698927189243950116657457 : Rat) / (693 * 2 ^ 390))
def q11EdgeS000G014082P01AtanH1 : Rat := ((1927212777591393367567549311659607232676728584389865054941460309059367100897447251041290872862591 : Rat) / (693 * 2 ^ 312))
def q11EdgeS000G014082P01AtanH2 : Rat := ((19129492891590308358337820582311851383816206679736459500803151515341423637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G014082P01AtanH3 : Rat := ((9041935842975912579282632432281203753306940943839 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G014082P01AtanH4 : Rat := ((3324118400034298343522759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G014082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G014082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G014082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G014082P01AtanP1 : Rat := ((47511545103542991025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G014082P01AtanP2 : Rat := ((2257346918125999965758918240403230550625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G014082P01AtanP3 : Rat := ((107250039914887214726985127403964885131174958909370183140625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G014082P01AtanP4 : Rat := ((5095615108772949992763875233347679690426867613648097096001706676957340687890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G014082P01AtanP5 : Rat := ((242100547070761137838482492387107532488040768725328111079882491978692433009922885919751310556640625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G014082P01AtanP6 : Rat := ((11502571061744900757159674203890997558502417007247120425297584908082260497114821723287989893051714922713852988525390625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G014082P01AtanH6_exact : hsum (-q11EdgeS000G014082P01AtanDown ^ 2) 6 0 = q11EdgeS000G014082P01AtanH6 := by
  have hBridge1 : q11EdgeS000G014082P01AtanDown = N3.frac (6892861895) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6892861895 : Int) * (6892861895 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (47511545103542991025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G014082P01AtanDown * q11EdgeS000G014082P01AtanDown) = N3.frac (47511545103542991025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P01AtanDown ^ 2) = (q11EdgeS000G014082P01AtanDown * q11EdgeS000G014082P01AtanDown) := pow_two q11EdgeS000G014082P01AtanDown
  have hBridge8 : (q11EdgeS000G014082P01AtanDown ^ 2) = N3.frac (47511545103542991025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082P01AtanDown ^ 2)) = N3.frac (-47511545103542991025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47511545103542991025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G014082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G014082P01AtanH5_exact : hsum (-q11EdgeS000G014082P01AtanDown ^ 2) 5 1 = q11EdgeS000G014082P01AtanH5 := by
  have hBridge1 : q11EdgeS000G014082P01AtanDown = N3.frac (6892861895) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6892861895 : Int) * (6892861895 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (47511545103542991025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G014082P01AtanDown * q11EdgeS000G014082P01AtanDown) = N3.frac (47511545103542991025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P01AtanDown ^ 2) = (q11EdgeS000G014082P01AtanDown * q11EdgeS000G014082P01AtanDown) := pow_two q11EdgeS000G014082P01AtanDown
  have hBridge8 : (q11EdgeS000G014082P01AtanDown ^ 2) = N3.frac (47511545103542991025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082P01AtanDown ^ 2)) = N3.frac (-47511545103542991025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47511545103542991025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-47511545103542991025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G014082P01AtanDown ^ 2)) * q11EdgeS000G014082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G014082P01AtanDown ^ 2)) * q11EdgeS000G014082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G014082P01AtanDown ^ 2)) * q11EdgeS000G014082P01AtanH6)) = q11EdgeS000G014082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082P01AtanDown ^ 2) 5 0 q11EdgeS000G014082P01AtanH6 q11EdgeS000G014082P01AtanH5 q11EdgeS000G014082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c1a2b6c5a5064fc5 : q11EdgeS000G014082P01AtanH4 = N3.frac (3324118400034298343522759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G014082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P01AtanH4_exact : hsum (-q11EdgeS000G014082P01AtanDown ^ 2) 4 2 = q11EdgeS000G014082P01AtanH4 := by
  have hBridge1 : q11EdgeS000G014082P01AtanDown = N3.frac (6892861895) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6892861895 : Int) * (6892861895 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (47511545103542991025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G014082P01AtanDown * q11EdgeS000G014082P01AtanDown) = N3.frac (47511545103542991025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P01AtanDown ^ 2) = (q11EdgeS000G014082P01AtanDown * q11EdgeS000G014082P01AtanDown) := pow_two q11EdgeS000G014082P01AtanDown
  have hBridge8 : (q11EdgeS000G014082P01AtanDown ^ 2) = N3.frac (47511545103542991025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082P01AtanDown ^ 2)) = N3.frac (-47511545103542991025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47511545103542991025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082P01AtanH4 = N3.frac (3324118400034298343522759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c1a2b6c5a5064fc5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-47511545103542991025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-47511545103542991025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G014082P01AtanDown ^ 2)) * q11EdgeS000G014082P01AtanH5) = N3.frac (-47511545103542991025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-47511545103542991025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324118400034298343522759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G014082P01AtanDown ^ 2)) * q11EdgeS000G014082P01AtanH5)) = N3.frac (3324118400034298343522759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324118400034298343522759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324118400034298343522759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G014082P01AtanDown ^ 2)) * q11EdgeS000G014082P01AtanH5)) = q11EdgeS000G014082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082P01AtanDown ^ 2) 4 1 q11EdgeS000G014082P01AtanH5 q11EdgeS000G014082P01AtanH4 q11EdgeS000G014082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_49e7c42fecb132b7 : q11EdgeS000G014082P01AtanH3 = N3.frac (9041935842975912579282632432281203753306940943839) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G014082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P01AtanH3_exact : hsum (-q11EdgeS000G014082P01AtanDown ^ 2) 3 3 = q11EdgeS000G014082P01AtanH3 := by
  have hBridge1 : q11EdgeS000G014082P01AtanDown = N3.frac (6892861895) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6892861895 : Int) * (6892861895 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (47511545103542991025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G014082P01AtanDown * q11EdgeS000G014082P01AtanDown) = N3.frac (47511545103542991025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P01AtanDown ^ 2) = (q11EdgeS000G014082P01AtanDown * q11EdgeS000G014082P01AtanDown) := pow_two q11EdgeS000G014082P01AtanDown
  have hBridge8 : (q11EdgeS000G014082P01AtanDown ^ 2) = N3.frac (47511545103542991025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082P01AtanDown ^ 2)) = N3.frac (-47511545103542991025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47511545103542991025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082P01AtanH3 = N3.frac (9041935842975912579282632432281203753306940943839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_49e7c42fecb132b7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082P01AtanH4 = N3.frac (3324118400034298343522759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c1a2b6c5a5064fc5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-47511545103542991025 : Int) * (3324118400034298343522759 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-157934001292746728952495735828204402020237975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G014082P01AtanDown ^ 2)) * q11EdgeS000G014082P01AtanH4) = N3.frac (-157934001292746728952495735828204402020237975) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-157934001292746728952495735828204402020237975 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9041935842975912579282632432281203753306940943839 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G014082P01AtanDown ^ 2)) * q11EdgeS000G014082P01AtanH4)) = N3.frac (9041935842975912579282632432281203753306940943839) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9041935842975912579282632432281203753306940943839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9041935842975912579282632432281203753306940943839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G014082P01AtanDown ^ 2)) * q11EdgeS000G014082P01AtanH4)) = q11EdgeS000G014082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082P01AtanDown ^ 2) 3 2 q11EdgeS000G014082P01AtanH4 q11EdgeS000G014082P01AtanH3 q11EdgeS000G014082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a01d3717caa57e4e : q11EdgeS000G014082P01AtanH2 = N3.frac (19129492891590308358337820582311851383816206679736459500803151515341423637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G014082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P01AtanH2_exact : hsum (-q11EdgeS000G014082P01AtanDown ^ 2) 2 4 = q11EdgeS000G014082P01AtanH2 := by
  have hBridge1 : q11EdgeS000G014082P01AtanDown = N3.frac (6892861895) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6892861895 : Int) * (6892861895 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (47511545103542991025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G014082P01AtanDown * q11EdgeS000G014082P01AtanDown) = N3.frac (47511545103542991025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P01AtanDown ^ 2) = (q11EdgeS000G014082P01AtanDown * q11EdgeS000G014082P01AtanDown) := pow_two q11EdgeS000G014082P01AtanDown
  have hBridge8 : (q11EdgeS000G014082P01AtanDown ^ 2) = N3.frac (47511545103542991025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082P01AtanDown ^ 2)) = N3.frac (-47511545103542991025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47511545103542991025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082P01AtanH2 = N3.frac (19129492891590308358337820582311851383816206679736459500803151515341423637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a01d3717caa57e4e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082P01AtanH3 = N3.frac (9041935842975912579282632432281203753306940943839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_49e7c42fecb132b7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-47511545103542991025 : Int) * (9041935842975912579282632432281203753306940943839 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-429596342626892086264533584012634075653478223970406021473126606044975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G014082P01AtanDown ^ 2)) * q11EdgeS000G014082P01AtanH3) = N3.frac (-429596342626892086264533584012634075653478223970406021473126606044975) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-429596342626892086264533584012634075653478223970406021473126606044975 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19129492891590308358337820582311851383816206679736459500803151515341423637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G014082P01AtanDown ^ 2)) * q11EdgeS000G014082P01AtanH3)) = N3.frac (19129492891590308358337820582311851383816206679736459500803151515341423637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19129492891590308358337820582311851383816206679736459500803151515341423637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19129492891590308358337820582311851383816206679736459500803151515341423637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G014082P01AtanDown ^ 2)) * q11EdgeS000G014082P01AtanH3)) = q11EdgeS000G014082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082P01AtanDown ^ 2) 2 3 q11EdgeS000G014082P01AtanH3 q11EdgeS000G014082P01AtanH2 q11EdgeS000G014082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_546babb27ce497ef : q11EdgeS000G014082P01AtanH1 = N3.frac (1927212777591393367567549311659607232676728584389865054941460309059367100897447251041290872862591) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G014082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P01AtanH1_exact : hsum (-q11EdgeS000G014082P01AtanDown ^ 2) 1 5 = q11EdgeS000G014082P01AtanH1 := by
  have hBridge1 : q11EdgeS000G014082P01AtanDown = N3.frac (6892861895) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6892861895 : Int) * (6892861895 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (47511545103542991025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G014082P01AtanDown * q11EdgeS000G014082P01AtanDown) = N3.frac (47511545103542991025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P01AtanDown ^ 2) = (q11EdgeS000G014082P01AtanDown * q11EdgeS000G014082P01AtanDown) := pow_two q11EdgeS000G014082P01AtanDown
  have hBridge8 : (q11EdgeS000G014082P01AtanDown ^ 2) = N3.frac (47511545103542991025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082P01AtanDown ^ 2)) = N3.frac (-47511545103542991025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47511545103542991025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082P01AtanH1 = N3.frac (1927212777591393367567549311659607232676728584389865054941460309059367100897447251041290872862591) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_546babb27ce497ef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082P01AtanH2 = N3.frac (19129492891590308358337820582311851383816206679736459500803151515341423637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a01d3717caa57e4e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-47511545103542991025 : Int) * (19129492891590308358337820582311851383816206679736459500803151515341423637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-181774352865339593583556016824558234305574455395842940440516748963979787427620268491322771585 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G014082P01AtanDown ^ 2)) * q11EdgeS000G014082P01AtanH2) = N3.frac (-181774352865339593583556016824558234305574455395842940440516748963979787427620268491322771585) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-181774352865339593583556016824558234305574455395842940440516748963979787427620268491322771585 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1927212777591393367567549311659607232676728584389865054941460309059367100897447251041290872862591 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G014082P01AtanDown ^ 2)) * q11EdgeS000G014082P01AtanH2)) = N3.frac (1927212777591393367567549311659607232676728584389865054941460309059367100897447251041290872862591) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1927212777591393367567549311659607232676728584389865054941460309059367100897447251041290872862591 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1927212777591393367567549311659607232676728584389865054941460309059367100897447251041290872862591 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G014082P01AtanDown ^ 2)) * q11EdgeS000G014082P01AtanH2)) = q11EdgeS000G014082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082P01AtanDown ^ 2) 1 4 q11EdgeS000G014082P01AtanH2 q11EdgeS000G014082P01AtanH1 q11EdgeS000G014082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_711a41b925f2f3de : q11EdgeS000G014082P01AtanH0 = N3.frac (1747466213965681284170070688397333633744720534623545393651201089648781899225077148658072157698331698927189243950116657457) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G014082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P01AtanH0_exact : hsum (-q11EdgeS000G014082P01AtanDown ^ 2) 0 6 = q11EdgeS000G014082P01AtanH0 := by
  have hBridge1 : q11EdgeS000G014082P01AtanDown = N3.frac (6892861895) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6892861895 : Int) * (6892861895 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (47511545103542991025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G014082P01AtanDown * q11EdgeS000G014082P01AtanDown) = N3.frac (47511545103542991025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P01AtanDown ^ 2) = (q11EdgeS000G014082P01AtanDown * q11EdgeS000G014082P01AtanDown) := pow_two q11EdgeS000G014082P01AtanDown
  have hBridge8 : (q11EdgeS000G014082P01AtanDown ^ 2) = N3.frac (47511545103542991025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082P01AtanDown ^ 2)) = N3.frac (-47511545103542991025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47511545103542991025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082P01AtanH0 = N3.frac (1747466213965681284170070688397333633744720534623545393651201089648781899225077148658072157698331698927189243950116657457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_711a41b925f2f3de
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082P01AtanH1 = N3.frac (1927212777591393367567549311659607232676728584389865054941460309059367100897447251041290872862591) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_546babb27ce497ef
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-47511545103542991025 : Int) * (1927212777591393367567549311659607232676728584389865054941460309059367100897447251041290872862591 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-91564856806657852929298124235925738176061500138096965641619416324352784367136379373379238324079573866320675971245775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G014082P01AtanDown ^ 2)) * q11EdgeS000G014082P01AtanH1) = N3.frac (-91564856806657852929298124235925738176061500138096965641619416324352784367136379373379238324079573866320675971245775) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-91564856806657852929298124235925738176061500138096965641619416324352784367136379373379238324079573866320675971245775 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1747466213965681284170070688397333633744720534623545393651201089648781899225077148658072157698331698927189243950116657457 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G014082P01AtanDown ^ 2)) * q11EdgeS000G014082P01AtanH1)) = N3.frac (1747466213965681284170070688397333633744720534623545393651201089648781899225077148658072157698331698927189243950116657457) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1747466213965681284170070688397333633744720534623545393651201089648781899225077148658072157698331698927189243950116657457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1747466213965681284170070688397333633744720534623545393651201089648781899225077148658072157698331698927189243950116657457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G014082P01AtanDown ^ 2)) * q11EdgeS000G014082P01AtanH1)) = q11EdgeS000G014082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082P01AtanDown ^ 2) 0 5 q11EdgeS000G014082P01AtanH1 q11EdgeS000G014082P01AtanH0 q11EdgeS000G014082P01AtanH1_exact hBridge33
theorem q11EdgeS000G014082P01AtanP0_exact : (q11EdgeS000G014082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G014082P01AtanP0 := by
  have hBridge1 : q11EdgeS000G014082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G014082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b0c939c621f3db0d : q11EdgeS000G014082P01AtanP1 = N3.frac (47511545103542991025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G014082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P01AtanP1_exact : (q11EdgeS000G014082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G014082P01AtanP1 := by
  have hBridge1 : q11EdgeS000G014082P01AtanP1 = N3.frac (47511545103542991025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b0c939c621f3db0d
  have hBridge2 : q11EdgeS000G014082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G014082P01AtanDown = N3.frac (6892861895) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6892861895 : Int) * (6892861895 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (47511545103542991025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G014082P01AtanDown * q11EdgeS000G014082P01AtanDown) = N3.frac (47511545103542991025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P01AtanDown ^ 2) = (q11EdgeS000G014082P01AtanDown * q11EdgeS000G014082P01AtanDown) := pow_two q11EdgeS000G014082P01AtanDown
  have hBridge10 : (q11EdgeS000G014082P01AtanDown ^ 2) = N3.frac (47511545103542991025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (47511545103542991025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (47511545103542991025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P01AtanP0 * (q11EdgeS000G014082P01AtanDown ^ 2)) = N3.frac (47511545103542991025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47511545103542991025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (47511545103542991025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082P01AtanP0 * (q11EdgeS000G014082P01AtanDown ^ 2)) = q11EdgeS000G014082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P01AtanDown ^ 2) 0 q11EdgeS000G014082P01AtanP0 q11EdgeS000G014082P01AtanP1 q11EdgeS000G014082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3ea76c1c677f054e : q11EdgeS000G014082P01AtanP2 = N3.frac (2257346918125999965758918240403230550625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G014082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P01AtanP2_exact : (q11EdgeS000G014082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G014082P01AtanP2 := by
  have hBridge1 : q11EdgeS000G014082P01AtanP2 = N3.frac (2257346918125999965758918240403230550625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3ea76c1c677f054e
  have hBridge2 : q11EdgeS000G014082P01AtanP1 = N3.frac (47511545103542991025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b0c939c621f3db0d
  have hBridge3 : q11EdgeS000G014082P01AtanDown = N3.frac (6892861895) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6892861895 : Int) * (6892861895 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (47511545103542991025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G014082P01AtanDown * q11EdgeS000G014082P01AtanDown) = N3.frac (47511545103542991025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P01AtanDown ^ 2) = (q11EdgeS000G014082P01AtanDown * q11EdgeS000G014082P01AtanDown) := pow_two q11EdgeS000G014082P01AtanDown
  have hBridge10 : (q11EdgeS000G014082P01AtanDown ^ 2) = N3.frac (47511545103542991025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47511545103542991025 : Int) * (47511545103542991025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (2257346918125999965758918240403230550625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P01AtanP1 * (q11EdgeS000G014082P01AtanDown ^ 2)) = N3.frac (2257346918125999965758918240403230550625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2257346918125999965758918240403230550625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (2257346918125999965758918240403230550625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082P01AtanP1 * (q11EdgeS000G014082P01AtanDown ^ 2)) = q11EdgeS000G014082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P01AtanDown ^ 2) 1 q11EdgeS000G014082P01AtanP1 q11EdgeS000G014082P01AtanP2 q11EdgeS000G014082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_960b5f6c74b7bc78 : q11EdgeS000G014082P01AtanP3 = N3.frac (107250039914887214726985127403964885131174958909370183140625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G014082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P01AtanP3_exact : (q11EdgeS000G014082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G014082P01AtanP3 := by
  have hBridge1 : q11EdgeS000G014082P01AtanP3 = N3.frac (107250039914887214726985127403964885131174958909370183140625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_960b5f6c74b7bc78
  have hBridge2 : q11EdgeS000G014082P01AtanP2 = N3.frac (2257346918125999965758918240403230550625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3ea76c1c677f054e
  have hBridge3 : q11EdgeS000G014082P01AtanDown = N3.frac (6892861895) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6892861895 : Int) * (6892861895 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (47511545103542991025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G014082P01AtanDown * q11EdgeS000G014082P01AtanDown) = N3.frac (47511545103542991025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P01AtanDown ^ 2) = (q11EdgeS000G014082P01AtanDown * q11EdgeS000G014082P01AtanDown) := pow_two q11EdgeS000G014082P01AtanDown
  have hBridge10 : (q11EdgeS000G014082P01AtanDown ^ 2) = N3.frac (47511545103542991025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2257346918125999965758918240403230550625 : Int) * (47511545103542991025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (107250039914887214726985127403964885131174958909370183140625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P01AtanP2 * (q11EdgeS000G014082P01AtanDown ^ 2)) = N3.frac (107250039914887214726985127403964885131174958909370183140625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (107250039914887214726985127403964885131174958909370183140625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (107250039914887214726985127403964885131174958909370183140625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082P01AtanP2 * (q11EdgeS000G014082P01AtanDown ^ 2)) = q11EdgeS000G014082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P01AtanDown ^ 2) 2 q11EdgeS000G014082P01AtanP2 q11EdgeS000G014082P01AtanP3 q11EdgeS000G014082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bf2b5a24347e47f8 : q11EdgeS000G014082P01AtanP4 = N3.frac (5095615108772949992763875233347679690426867613648097096001706676957340687890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G014082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P01AtanP4_exact : (q11EdgeS000G014082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G014082P01AtanP4 := by
  have hBridge1 : q11EdgeS000G014082P01AtanP4 = N3.frac (5095615108772949992763875233347679690426867613648097096001706676957340687890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_bf2b5a24347e47f8
  have hBridge2 : q11EdgeS000G014082P01AtanP3 = N3.frac (107250039914887214726985127403964885131174958909370183140625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_960b5f6c74b7bc78
  have hBridge3 : q11EdgeS000G014082P01AtanDown = N3.frac (6892861895) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6892861895 : Int) * (6892861895 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (47511545103542991025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G014082P01AtanDown * q11EdgeS000G014082P01AtanDown) = N3.frac (47511545103542991025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P01AtanDown ^ 2) = (q11EdgeS000G014082P01AtanDown * q11EdgeS000G014082P01AtanDown) := pow_two q11EdgeS000G014082P01AtanDown
  have hBridge10 : (q11EdgeS000G014082P01AtanDown ^ 2) = N3.frac (47511545103542991025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (107250039914887214726985127403964885131174958909370183140625 : Int) * (47511545103542991025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (5095615108772949992763875233347679690426867613648097096001706676957340687890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P01AtanP3 * (q11EdgeS000G014082P01AtanDown ^ 2)) = N3.frac (5095615108772949992763875233347679690426867613648097096001706676957340687890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5095615108772949992763875233347679690426867613648097096001706676957340687890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (5095615108772949992763875233347679690426867613648097096001706676957340687890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082P01AtanP3 * (q11EdgeS000G014082P01AtanDown ^ 2)) = q11EdgeS000G014082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P01AtanDown ^ 2) 3 q11EdgeS000G014082P01AtanP3 q11EdgeS000G014082P01AtanP4 q11EdgeS000G014082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_38657be7da2dc8b0 : q11EdgeS000G014082P01AtanP5 = N3.frac (242100547070761137838482492387107532488040768725328111079882491978692433009922885919751310556640625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G014082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P01AtanP5_exact : (q11EdgeS000G014082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G014082P01AtanP5 := by
  have hBridge1 : q11EdgeS000G014082P01AtanP5 = N3.frac (242100547070761137838482492387107532488040768725328111079882491978692433009922885919751310556640625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_38657be7da2dc8b0
  have hBridge2 : q11EdgeS000G014082P01AtanP4 = N3.frac (5095615108772949992763875233347679690426867613648097096001706676957340687890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_bf2b5a24347e47f8
  have hBridge3 : q11EdgeS000G014082P01AtanDown = N3.frac (6892861895) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6892861895 : Int) * (6892861895 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (47511545103542991025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G014082P01AtanDown * q11EdgeS000G014082P01AtanDown) = N3.frac (47511545103542991025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P01AtanDown ^ 2) = (q11EdgeS000G014082P01AtanDown * q11EdgeS000G014082P01AtanDown) := pow_two q11EdgeS000G014082P01AtanDown
  have hBridge10 : (q11EdgeS000G014082P01AtanDown ^ 2) = N3.frac (47511545103542991025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5095615108772949992763875233347679690426867613648097096001706676957340687890625 : Int) * (47511545103542991025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (242100547070761137838482492387107532488040768725328111079882491978692433009922885919751310556640625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P01AtanP4 * (q11EdgeS000G014082P01AtanDown ^ 2)) = N3.frac (242100547070761137838482492387107532488040768725328111079882491978692433009922885919751310556640625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (242100547070761137838482492387107532488040768725328111079882491978692433009922885919751310556640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (242100547070761137838482492387107532488040768725328111079882491978692433009922885919751310556640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082P01AtanP4 * (q11EdgeS000G014082P01AtanDown ^ 2)) = q11EdgeS000G014082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P01AtanDown ^ 2) 4 q11EdgeS000G014082P01AtanP4 q11EdgeS000G014082P01AtanP5 q11EdgeS000G014082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_396383585cbdcc46 : q11EdgeS000G014082P01AtanP6 = N3.frac (11502571061744900757159674203890997558502417007247120425297584908082260497114821723287989893051714922713852988525390625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G014082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P01AtanP6_exact : (q11EdgeS000G014082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G014082P01AtanP6 := by
  have hBridge1 : q11EdgeS000G014082P01AtanP6 = N3.frac (11502571061744900757159674203890997558502417007247120425297584908082260497114821723287989893051714922713852988525390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_396383585cbdcc46
  have hBridge2 : q11EdgeS000G014082P01AtanP5 = N3.frac (242100547070761137838482492387107532488040768725328111079882491978692433009922885919751310556640625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_38657be7da2dc8b0
  have hBridge3 : q11EdgeS000G014082P01AtanDown = N3.frac (6892861895) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6892861895 : Int) * (6892861895 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (47511545103542991025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G014082P01AtanDown * q11EdgeS000G014082P01AtanDown) = N3.frac (47511545103542991025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P01AtanDown ^ 2) = (q11EdgeS000G014082P01AtanDown * q11EdgeS000G014082P01AtanDown) := pow_two q11EdgeS000G014082P01AtanDown
  have hBridge10 : (q11EdgeS000G014082P01AtanDown ^ 2) = N3.frac (47511545103542991025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (242100547070761137838482492387107532488040768725328111079882491978692433009922885919751310556640625 : Int) * (47511545103542991025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (11502571061744900757159674203890997558502417007247120425297584908082260497114821723287989893051714922713852988525390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P01AtanP5 * (q11EdgeS000G014082P01AtanDown ^ 2)) = N3.frac (11502571061744900757159674203890997558502417007247120425297584908082260497114821723287989893051714922713852988525390625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11502571061744900757159674203890997558502417007247120425297584908082260497114821723287989893051714922713852988525390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (11502571061744900757159674203890997558502417007247120425297584908082260497114821723287989893051714922713852988525390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082P01AtanP5 * (q11EdgeS000G014082P01AtanDown ^ 2)) = q11EdgeS000G014082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P01AtanDown ^ 2) 5 q11EdgeS000G014082P01AtanP5 q11EdgeS000G014082P01AtanP6 q11EdgeS000G014082P01AtanP5_exact hBridge19
def q11EdgeS000G014082P01AtanSeries : QI := ⟨((47325082409838679991019112588305960256485781603915949273967141904992318477443532160802752145691454383567934980271774495750910696451321699006587900865876205 : Rat) / (9009 * 2 ^ 507)), ((47325082413271765036160430243394165815851401032210047738669720790722803786688341453425133401994052197165628881315838449999819063837675343490192722926956307 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS000G014082P01AtanShifted : QI := ⟨((47325082409838679991019112588305960256485781603915949273967141904992318477443532160802752145691454383567934980271774495750910696451321699006587900865876205 : Rat) / (9009 * 2 ^ 507)), ((47325082413271765036160430243394165815851401032210047738669720790722803786688341453425133401994052197165628881315838449999819063837675343490192722926956307 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS000G014082P01AtanPositive : QI := ⟨((560949935920011086372081712578787597575958576138912501438198333247896879929027107392728613778035841921179164750493483898069273003945707424233281412467810572980131096976221 : Rat) / (859165191650390625 * 2 ^ 507)), ((560949935920338490877240604474698953978147150744346422923392272926959126876301886839438851820319931407793531021376383097305494772826711223624618741489558568914728063837347 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G014082P01AtanValue : QI := ⟨((1713323824703 : Rat) / 1099511627776), ((1713323824705 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_4caa02338067fa1c : q11EdgeS000G014082P01AtanSeries.lo = N3.frac (47325082409838679991019112588305960256485781603915949273967141904992318477443532160802752145691454383567934980271774495750910696451321699006587900865876205) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G014082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5db1e55d4fb3d877 : q11EdgeS000G014082P01AtanSeries.hi = N3.frac (47325082413271765036160430243394165815851401032210047738669720790722803786688341453425133401994052197165628881315838449999819063837675343490192722926956307) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G014082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P01AtanSeries_exact : atser q11EdgeS000G014082P01AtanRatio = q11EdgeS000G014082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G014082P01AtanRatio q11EdgeS000G014082P01AtanDown q11EdgeS000G014082P01AtanUp q11EdgeS000G014082P01AtanH0 q11EdgeS000G014082P01AtanP6 q11EdgeS000G014082P01AtanSeries
    q11EdgeS000G014082P01AtanDown_exact q11EdgeS000G014082P01AtanUp_exact q11EdgeS000G014082P01AtanH0_exact q11EdgeS000G014082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082P01AtanDown = N3.frac (6892861895) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G014082P01AtanUp = N3.frac (13785723791) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G014082P01AtanH0 = N3.frac (1747466213965681284170070688397333633744720534623545393651201089648781899225077148658072157698331698927189243950116657457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_711a41b925f2f3de
  have hBridge7 : q11EdgeS000G014082P01AtanP6 = N3.frac (11502571061744900757159674203890997558502417007247120425297584908082260497114821723287989893051714922713852988525390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_396383585cbdcc46
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (6892861895 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6892861895 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G014082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (6892861895 : Int) * (1747466213965681284170070688397333633744720534623545393651201089648781899225077148658072157698331698927189243950116657457 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (12045043279043961361370546947510399623640870330530664213701138911822567686334264306420475959959261472605835119077618388990122901015 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G014082P01AtanDown * q11EdgeS000G014082P01AtanH0) = N3.frac (12045043279043961361370546947510399623640870330530664213701138911822567686334264306420475959959261472605835119077618388990122901015) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6892861895 : Int) * (11502571061744900757159674203890997558502417007247120425297584908082260497114821723287989893051714922713852988525390625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (79285633766031118639582566750614717804539343454653615228009917048447290906026512096170019644961291055177187253238537279052734375 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G014082P01AtanDown * q11EdgeS000G014082P01AtanP6) = N3.frac (79285633766031118639582566750614717804539343454653615228009917048447290906026512096170019644961291055177187253238537279052734375) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (79285633766031118639582566750614717804539343454653615228009917048447290906026512096170019644961291055177187253238537279052734375 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (79285633766031118639582566750614717804539343454653615228009917048447290906026512096170019644961291055177187253238537279052734375 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G014082P01AtanDown * q11EdgeS000G014082P01AtanP6) / (13 : Rat)) = N3.frac (79285633766031118639582566750614717804539343454653615228009917048447290906026512096170019644961291055177187253238537279052734375) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((12045043279043961361370546947510399623640870330530664213701138911822567686334264306420475959959261472605835119077618388990122901015 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (79285633766031118639582566750614717804539343454653615228009917048447290906026512096170019644961291055177187253238537279052734375 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (47325082409838679991019112588305960256485781603915949273967141904992318477443532160802752145691454383567934980271774495750910696451321699006587900865876205 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G014082P01AtanDown * q11EdgeS000G014082P01AtanH0) - ((q11EdgeS000G014082P01AtanDown * q11EdgeS000G014082P01AtanP6) / (13 : Rat))) = N3.frac (47325082409838679991019112588305960256485781603915949273967141904992318477443532160802752145691454383567934980271774495750910696451321699006587900865876205) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((12045043279043961361370546947510399623640870330530664213701138911822567686334264306420475959959261472605835119077618388990122901015 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (79285633766031118639582566750614717804539343454653615228009917048447290906026512096170019644961291055177187253238537279052734375 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (47325082409838679991019222478194359975616216065353465625966018996522346627354238182547781293636650136313700271919002412100313172032854687619256667955719955 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G014082P01AtanDown * q11EdgeS000G014082P01AtanH0) + ((q11EdgeS000G014082P01AtanDown * q11EdgeS000G014082P01AtanP6) / (13 : Rat))) = N3.frac (47325082409838679991019222478194359975616216065353465625966018996522346627354238182547781293636650136313700271919002412100313172032854687619256667955719955) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((13785723791 : Int) * 549755813888 - (6892861895 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G014082P01AtanUp - q11EdgeS000G014082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((47325082409838679991019222478194359975616216065353465625966018996522346627354238182547781293636650136313700271919002412100313172032854687619256667955719955 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (47325082413271765036160430243394165815851401032210047738669720790722803786688341453425133401994052197165628881315838449999819063837675343490192722926956307 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G014082P01AtanDown * q11EdgeS000G014082P01AtanH0) + ((q11EdgeS000G014082P01AtanDown * q11EdgeS000G014082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G014082P01AtanUp - q11EdgeS000G014082P01AtanDown)) = N3.frac (47325082413271765036160430243394165815851401032210047738669720790722803786688341453425133401994052197165628881315838449999819063837675343490192722926956307) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G014082P01AtanSeries.lo = N3.frac (47325082409838679991019112588305960256485781603915949273967141904992318477443532160802752145691454383567934980271774495750910696451321699006587900865876205) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4caa02338067fa1c
  have hBridge52 : q11EdgeS000G014082P01AtanSeries.hi = N3.frac (47325082413271765036160430243394165815851401032210047738669720790722803786688341453425133401994052197165628881315838449999819063837675343490192722926956307) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5db1e55d4fb3d877
  have hInt53 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (47325082409838679991019112588305960256485781603915949273967141904992318477443532160802752145691454383567934980271774495750910696451321699006587900865876205 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (47325082409838679991019112588305960256485781603915949273967141904992318477443532160802752145691454383567934980271774495750910696451321699006587900865876205 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G014082P01AtanDown * q11EdgeS000G014082P01AtanH0) - ((q11EdgeS000G014082P01AtanDown * q11EdgeS000G014082P01AtanP6) / (13 : Rat))) = q11EdgeS000G014082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (47325082413271765036160430243394165815851401032210047738669720790722803786688341453425133401994052197165628881315838449999819063837675343490192722926956307 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (47325082413271765036160430243394165815851401032210047738669720790722803786688341453425133401994052197165628881315838449999819063837675343490192722926956307 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G014082P01AtanDown * q11EdgeS000G014082P01AtanH0) + ((q11EdgeS000G014082P01AtanDown * q11EdgeS000G014082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G014082P01AtanUp - q11EdgeS000G014082P01AtanDown)) = q11EdgeS000G014082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_cd5525f15ee8c8d4 : q11EdgeS000G014082P01AtanShifted.lo = N3.frac (47325082409838679991019112588305960256485781603915949273967141904992318477443532160802752145691454383567934980271774495750910696451321699006587900865876205) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G014082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b1eac9072f63144c : q11EdgeS000G014082P01AtanShifted.hi = N3.frac (47325082413271765036160430243394165815851401032210047738669720790722803786688341453425133401994052197165628881315838449999819063837675343490192722926956307) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G014082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P01AtanShifted_exact : atanS q11EdgeS000G014082P01AtanReduced = q11EdgeS000G014082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G014082P01AtanReduced q11EdgeS000G014082P01AtanRatio q11EdgeS000G014082P01AtanIndex q11EdgeS000G014082P01AtanSeries q11EdgeS000G014082P01AtanShifted
    q11EdgeS000G014082P01AtanIndex_exact q11EdgeS000G014082P01AtanRatio_exact q11EdgeS000G014082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082P01AtanSeries.lo = N3.frac (47325082409838679991019112588305960256485781603915949273967141904992318477443532160802752145691454383567934980271774495750910696451321699006587900865876205) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4caa02338067fa1c
  have hBridge5 : q11EdgeS000G014082P01AtanSeries.hi = N3.frac (47325082413271765036160430243394165815851401032210047738669720790722803786688341453425133401994052197165628881315838449999819063837675343490192722926956307) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5db1e55d4fb3d877
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (47325082409838679991019112588305960256485781603915949273967141904992318477443532160802752145691454383567934980271774495750910696451321699006587900865876205 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (47325082409838679991019112588305960256485781603915949273967141904992318477443532160802752145691454383567934980271774495750910696451321699006587900865876205 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G014082P01AtanSeries.lo) = N3.frac (47325082409838679991019112588305960256485781603915949273967141904992318477443532160802752145691454383567934980271774495750910696451321699006587900865876205) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (47325082413271765036160430243394165815851401032210047738669720790722803786688341453425133401994052197165628881315838449999819063837675343490192722926956307 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (47325082413271765036160430243394165815851401032210047738669720790722803786688341453425133401994052197165628881315838449999819063837675343490192722926956307 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G014082P01AtanSeries.hi) = N3.frac (47325082413271765036160430243394165815851401032210047738669720790722803786688341453425133401994052197165628881315838449999819063837675343490192722926956307) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G014082P01AtanShifted.lo = N3.frac (47325082409838679991019112588305960256485781603915949273967141904992318477443532160802752145691454383567934980271774495750910696451321699006587900865876205) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cd5525f15ee8c8d4
  have hBridge17 : q11EdgeS000G014082P01AtanShifted.hi = N3.frac (47325082413271765036160430243394165815851401032210047738669720790722803786688341453425133401994052197165628881315838449999819063837675343490192722926956307) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b1eac9072f63144c
  have hInt18 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (47325082409838679991019112588305960256485781603915949273967141904992318477443532160802752145691454383567934980271774495750910696451321699006587900865876205 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (47325082409838679991019112588305960256485781603915949273967141904992318477443532160802752145691454383567934980271774495750910696451321699006587900865876205 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G014082P01AtanSeries.lo) = q11EdgeS000G014082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (47325082413271765036160430243394165815851401032210047738669720790722803786688341453425133401994052197165628881315838449999819063837675343490192722926956307 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (47325082413271765036160430243394165815851401032210047738669720790722803786688341453425133401994052197165628881315838449999819063837675343490192722926956307 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G014082P01AtanSeries.hi) = q11EdgeS000G014082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G014082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_96e0cfd13d18fa74 : q11EdgeS000G014082P01AtanPositive.lo = N3.frac (560949935920011086372081712578787597575958576138912501438198333247896879929027107392728613778035841921179164750493483898069273003945707424233281412467810572980131096976221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G014082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_53ce47179d7cd5c7 : q11EdgeS000G014082P01AtanPositive.hi = N3.frac (560949935920338490877240604474698953978147150744346422923392272926959126876301886839438851820319931407793531021376383097305494772826711223624618741489558568914728063837347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G014082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P01AtanPositive_exact : atanP q11EdgeS000G014082P01AtanMagnitude = q11EdgeS000G014082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G014082P01AtanMagnitude q11EdgeS000G014082P01AtanReduced q11EdgeS000G014082P01AtanShifted q11EdgeS000G014082P01AtanPositive
    q11EdgeS000G014082P01AtanReduced_exact q11EdgeS000G014082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082P01AtanMagnitude = N3.frac (5078337588651618316807) (63672413775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (63672413775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63672413774999999999 rfl
  have hInt7 : (1 : Int) * 63672413775000000000 < (5078337588651618316807 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5014665174876618316806 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G014082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G014082P01AtanShifted.lo = N3.frac (47325082409838679991019112588305960256485781603915949273967141904992318477443532160802752145691454383567934980271774495750910696451321699006587900865876205) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cd5525f15ee8c8d4
  have hBridge24 : q11EdgeS000G014082P01AtanShifted.hi = N3.frac (47325082413271765036160430243394165815851401032210047738669720790722803786688341453425133401994052197165628881315838449999819063837675343490192722926956307) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b1eac9072f63144c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (47325082413271765036160430243394165815851401032210047738669720790722803786688341453425133401994052197165628881315838449999819063837675343490192722926956307 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (560949935920011086372081712578787597575958576138912501438198333247896879929027107392728613778035841921179164750493483898069273003945707424233281412467810572980131096976221 : Int) * 100000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G014082P01AtanShifted.hi) = N3.frac (560949935920011086372081712578787597575958576138912501438198333247896879929027107392728613778035841921179164750493483898069273003945707424233281412467810572980131096976221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (47325082409838679991019112588305960256485781603915949273967141904992318477443532160802752145691454383567934980271774495750910696451321699006587900865876205 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (560949935920338490877240604474698953978147150744346422923392272926959126876301886839438851820319931407793531021376383097305494772826711223624618741489558568914728063837347 : Int) * 200000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G014082P01AtanShifted.lo) = N3.frac (560949935920338490877240604474698953978147150744346422923392272926959126876301886839438851820319931407793531021376383097305494772826711223624618741489558568914728063837347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G014082P01AtanPositive.lo = N3.frac (560949935920011086372081712578787597575958576138912501438198333247896879929027107392728613778035841921179164750493483898069273003945707424233281412467810572980131096976221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_96e0cfd13d18fa74
  have hBridge46 : q11EdgeS000G014082P01AtanPositive.hi = N3.frac (560949935920338490877240604474698953978147150744346422923392272926959126876301886839438851820319931407793531021376383097305494772826711223624618741489558568914728063837347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_53ce47179d7cd5c7
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (560949935920011086372081712578787597575958576138912501438198333247896879929027107392728613778035841921179164750493483898069273003945707424233281412467810572980131096976221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (560949935920011086372081712578787597575958576138912501438198333247896879929027107392728613778035841921179164750493483898069273003945707424233281412467810572980131096976221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G014082P01AtanShifted.hi) = q11EdgeS000G014082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (560949935920338490877240604474698953978147150744346422923392272926959126876301886839438851820319931407793531021376383097305494772826711223624618741489558568914728063837347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (560949935920338490877240604474698953978147150744346422923392272926959126876301886839438851820319931407793531021376383097305494772826711223624618741489558568914728063837347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G014082P01AtanShifted.lo) = q11EdgeS000G014082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G014082P01AtanValue_exact : atanI q11EdgeS000G014082P01AtanArgument = q11EdgeS000G014082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G014082P01AtanArgument q11EdgeS000G014082P01AtanMagnitude q11EdgeS000G014082P01AtanPositive q11EdgeS000G014082P01AtanValue
    q11EdgeS000G014082P01AtanMagnitude_exact q11EdgeS000G014082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082P01AtanArgument = N3.frac (5078337588651618316807) (63672413775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (63672413775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63672413774999999999 rfl
  have hInt7 : (0 : Int) * 63672413775000000000 ≤ (5078337588651618316807 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5078337588651618316807 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G014082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G014082P01AtanPositive.lo = N3.frac (560949935920011086372081712578787597575958576138912501438198333247896879929027107392728613778035841921179164750493483898069273003945707424233281412467810572980131096976221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_96e0cfd13d18fa74
  have hBridge10 : q11EdgeS000G014082P01AtanPositive.hi = N3.frac (560949935920338490877240604474698953978147150744346422923392272926959126876301886839438851820319931407793531021376383097305494772826711223624618741489558568914728063837347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_53ce47179d7cd5c7
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1713323824703 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (560949935920011086372081712578787597575958576138912501438198333247896879929027107392728613778035841921179164750493483898069273003945707424233281412467810572980131096976221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 63958318005618035172747951285557550297182513891839651197767647465615697089186960990948627864970562179532777649668662659342175113571167619699539992341585742201263275114496 rfl
  have hInt13 : (560949935920011086372081712578787597575958576138912501438198333247896879929027107392728613778035841921179164750493483898069273003945707424233281412467810572980131096976221 : Int) * 1099511627776 < ((1713323824703 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 296026740423780672187467209587487380883478230649200030057786209164975970047162075446348494471016627173156896877982566341170987291481096858052372911133614257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G014082P01AtanPositive.lo) = N3.frac (1713323824703) 1099511627776 := root129_rdn_cert (1713323824703 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1713323824705 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (560949935920338490877240604474698953978147150744346422923392272926959126876301886839438851820319931407793531021376383097305494772826711223624618741489558568914728063837347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 63958319984668345806443027186951212446389716343368069518299957061203626556600402629870253982393394511970554356362566701307562222128767808161851803780927210190240871350271 rfl
  have hInt17 : (560949935920338490877240604474698953978147150744346422923392272926959126876301886839438851820319931407793531021376383097305494772826711223624618741489558568914728063837347 : Int) * 1099511627776 ≤ (1713323824705 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 296026738444730361553772133686093718734271028197671611737253899569388040579748633807426868353593794840719120171288662299205600182923496669590061099694272789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G014082P01AtanPositive.hi) = N3.frac (1713323824705) 1099511627776 := root129_rup_cert (1713323824705 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G014082P01AtanValue.lo = N3.frac (1713323824703) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G014082P01AtanValue.hi = N3.frac (1713323824705) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1713323824703 : Int) * 1099511627776 = (1713323824703 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G014082P01AtanPositive.lo) = q11EdgeS000G014082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1713323824705 : Int) * 1099511627776 = (1713323824705 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G014082P01AtanPositive.hi) = q11EdgeS000G014082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G014082P01 : EV := ⟨⟨((-303507932513 : Rat) / 549755813888), ((-607015865023 : Rat) / 1099511627776)⟩, ⟨((389583433703 : Rat) / 549755813888), ((779166867407 : Rat) / 1099511627776)⟩, ⟨((1713323824703 : Rat) / 1099511627776), ((1713323824705 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G014082P01AtU_exact : edge q11EdgeS000G014082P01U q11EdgeS000G014082Y = q11EdgeS000G014082P01 := by
  refine q11Edge082_exact q11EdgeS000G014082P01U q11EdgeS000G014082Y q11EdgeS000G014082P01LogArgument q11EdgeS000G014082P01AtanArgument q11EdgeS000G014082P01LogValue q11EdgeS000G014082P01AtanValue q11EdgeS000G014082P01
    q11EdgeS000G014082P01LogArgument_exact q11EdgeS000G014082P01AtanArgument_exact q11EdgeS000G014082P01LogValue_exact q11EdgeS000G014082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082P01U = N3.frac (5078337588651618316807) (2500309237144671902500) := rfl
  have hBridge5 : q11EdgeS000G014082Y = N3.frac (25468965510000000) (1000123694857868761) := rfl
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
  have hInt17 : 0 < (2500309237144671902500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2500309237144671902499 rfl
  have hInt18 : (0 : Int) * 2500309237144671902500 ≤ (5078337588651618316807 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5078337588651618316807 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G014082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000123694857868761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000123694857868760 rfl
  have hInt22 : (0 : Int) * 1000123694857868761 ≤ (25468965510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25468965510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G014082P01LogValue.lo = N3.frac (389583433703) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G014082P01LogValue.hi = N3.frac (779166867407) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (389583433703 : Int) * (549755813888 : Int) = (389583433703 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P01LogValue.lo) = N3.frac (389583433703) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (779166867407 : Int) * (1099511627776 : Int) = (779166867407 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P01LogValue.hi) = N3.frac (779166867407) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G014082P01AtanValue.lo = N3.frac (1713323824703) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G014082P01AtanValue.hi = N3.frac (1713323824705) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((389583433703 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-160172380185 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P01LogValue.lo) - (1 : Rat)) = N3.frac (-160172380185) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2500309237144671902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (274911907927630700592322576384000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5078337588651618316807 : Int) * (-160172380185 : Int) * (274911907927630700592322576384000 : Int) = (-162681883791456630111024115853859 : Int) * 2500309237144671902500 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G014082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P01LogValue.lo) - (1 : Rat))) = N3.frac (-162681883791456630111024115853859) (274911907927630700592322576384000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8590997122738459393510080512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (25468965510000000 : Int) * (1713323824703 : Int) * (8590997122738459393510080512 : Int) = (340910823428296820261953125 : Int) * 1000123694857868761 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G014082Y * q11EdgeS000G014082P01AtanValue.lo) = N3.frac (340910823428296820261953125) (8590997122738459393510080512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (274911907927630700592322576384000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8590997122738459393510080512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (274911907927630700592322576384000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-162681883791456630111024115853859 : Int) * 8590997122738459393510080512 + (340910823428296820261953125 : Int) * 274911907927630700592322576384000) * (274911907927630700592322576384000 : Int) = (-151772737441751131862641615853859 : Int) * 274911907927630700592322576384000 * 8590997122738459393510080512 := rfl
  have hBridge57 : ((q11EdgeS000G014082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082P01AtanValue.lo)) = N3.frac (-151772737441751131862641615853859) (274911907927630700592322576384000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((779166867407 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-320344760369 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P01LogValue.hi) - (1 : Rat)) = N3.frac (-320344760369) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2500309237144671902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2749119079276307005923225763840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5078337588651618316807 : Int) * (-320344760369 : Int) * (2749119079276307005923225763840000 : Int) = (-1626818837909487963521589540221783 : Int) * 2500309237144671902500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G014082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P01LogValue.hi) - (1 : Rat))) = N3.frac (-1626818837909487963521589540221783) (2749119079276307005923225763840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8590997122738459393510080512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (25468965510000000 : Int) * (1713323824705 : Int) * (8590997122738459393510080512 : Int) = (340910823428694772848046875 : Int) * 1000123694857868761 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G014082Y * q11EdgeS000G014082P01AtanValue.hi) = N3.frac (340910823428694772848046875) (8590997122738459393510080512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2749119079276307005923225763840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8590997122738459393510080512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2749119079276307005923225763840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1626818837909487963521589540221783 : Int) * 8590997122738459393510080512 + (340910823428694772848046875 : Int) * 2749119079276307005923225763840000) * (2749119079276307005923225763840000 : Int) = (-1517727374412305636210214540221783 : Int) * 2749119079276307005923225763840000 * 8590997122738459393510080512 := rfl
  have hBridge77 : ((q11EdgeS000G014082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082P01AtanValue.hi)) = N3.frac (-1517727374412305636210214540221783) (2749119079276307005923225763840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (274911907927630700592322576384000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-607015865026 : Int) * 274911907927630700592322576384000 ≤ (-151772737441751131862641615853859 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39567748539597387367321924796416 rfl
  have hInt80 : (-151772737441751131862641615853859 : Int) * 1099511627776 < ((-607015865026 : Int)+1) * 274911907927630700592322576384000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 235344159388033313225000651587583 rfl
  have hBridge81 : (rdn ((q11EdgeS000G014082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082P01AtanValue.lo))) = N3.frac (-607015865026) 1099511627776 := root129_rdn_cert (-607015865026 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2749119079276307005923225763840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-607015865023 : Int)-1) * 2749119079276307005923225763840000 < (-1517727374412305636210214540221783 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 621147673966101932344689549115391 rfl
  have hInt84 : (-1517727374412305636210214540221783 : Int) * 1099511627776 ≤ (-607015865023 : Int) * 2749119079276307005923225763840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2127971405310205073578536214724608 rfl
  have hBridge85 : (rup ((q11EdgeS000G014082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082P01AtanValue.hi))) = N3.frac (-607015865023) 1099511627776 := root129_rup_cert (-607015865023 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G014082P01.g.lo = N3.frac (-303507932513) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-607015865026 : Int) * 549755813888 = (-303507932513 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G014082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082P01AtanValue.lo))) = q11EdgeS000G014082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G014082P01.g.hi = N3.frac (-607015865023) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-607015865023 : Int) * 1099511627776 = (-607015865023 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G014082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082P01AtanValue.hi))) = q11EdgeS000G014082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G014082P01.l.lo = N3.frac (389583433703) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (389583433703 : Int) * 549755813888 = (389583433703 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P01LogValue.lo) = q11EdgeS000G014082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G014082P01.l.hi = N3.frac (779166867407) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (779166867407 : Int) * 1099511627776 = (779166867407 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P01LogValue.hi) = q11EdgeS000G014082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G014082P01.a.lo = N3.frac (1713323824703) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1713323824703 : Int) * 1099511627776 = (1713323824703 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G014082P01AtanValue.lo = q11EdgeS000G014082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G014082P01.a.hi = N3.frac (1713323824705) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1713323824705 : Int) * 1099511627776 = (1713323824705 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G014082P01AtanValue.hi = q11EdgeS000G014082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G014082P01_exact : edge (q11EdgeS000G014082X - pinnedEdge 1) q11EdgeS000G014082Y = q11EdgeS000G014082P01 := by
  rw [q11EdgeS000G014082P01U_exact]
  exact q11EdgeS000G014082P01AtU_exact

end Li2Lean.P0.Q11Data
end
