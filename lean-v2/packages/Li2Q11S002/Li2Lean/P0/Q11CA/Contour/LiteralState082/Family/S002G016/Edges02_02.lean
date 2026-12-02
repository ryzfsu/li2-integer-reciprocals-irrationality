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
def q11EdgeS002G016082P02U : Rat := ((148658207298149045741 : Rat) / 78554548910875045000)
def q11EdgeS002G016082P02LogArgument : Rat := ((22275246772374440415855508750268910239081 : Rat) / 6170817154591059718602667603752025000000)
def q11EdgeS002G016082P02AtanArgument : Rat := ((148658207298149045741 : Rat) / 13265902731250000000)
theorem q11EdgeS002G016082P02U_exact : q11EdgeS002G016082X - pinnedEdge 2 = q11EdgeS002G016082P02U := by
  have hBridge1 : q11EdgeS002G016082X = N3.frac (187935481753586568241) (78554548910875045000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187935481753586568241 : Int) * 32 - (16 : Int) * 78554548910875045000) * (78554548910875045000 : Int) = (148658207298149045741 : Int) * 78554548910875045000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G016082X - pinnedEdge 2) = N3.frac (148658207298149045741) (78554548910875045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G016082P02U = N3.frac (148658207298149045741) (78554548910875045000) := rfl
  have hInt9 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (148658207298149045741 : Int) * 78554548910875045000 = (148658207298149045741 : Int) * 78554548910875045000 := rfl
  have hBridge12 : (q11EdgeS002G016082X - pinnedEdge 2) = q11EdgeS002G016082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G016082P02LogArgument_exact : q11EdgeS002G016082P02U ^ 2 + q11EdgeS002G016082Y ^ 2 = q11EdgeS002G016082P02LogArgument := by
  have hBridge1 : q11EdgeS002G016082P02U = N3.frac (148658207298149045741) (78554548910875045000) := rfl
  have hInt2 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148658207298149045741 : Int) * (148658207298149045741 : Int) * (6170817154591059718602667603752025000000 : Int) = (22099262597099454206128946250268910239081 : Int) * 78554548910875045000 * 78554548910875045000 := rfl
  have hBridge6 : (q11EdgeS002G016082P02U * q11EdgeS002G016082P02U) = N3.frac (22099262597099454206128946250268910239081) (6170817154591059718602667603752025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P02U ^ 2) = (q11EdgeS002G016082P02U * q11EdgeS002G016082P02U) := pow_two q11EdgeS002G016082P02U
  have hBridge8 : (q11EdgeS002G016082P02U ^ 2) = N3.frac (22099262597099454206128946250268910239081) (6170817154591059718602667603752025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((22099262597099454206128946250268910239081 : Int) * 246832686183642388744106704150081 + (7039367010999448389062500000000 : Int) * 6170817154591059718602667603752025000000) * (6170817154591059718602667603752025000000 : Int) = (22275246772374440415855508750268910239081 : Int) * 6170817154591059718602667603752025000000 * 246832686183642388744106704150081 := rfl
  have hBridge21 : ((q11EdgeS002G016082P02U ^ 2) + (q11EdgeS002G016082Y ^ 2)) = N3.frac (22275246772374440415855508750268910239081) (6170817154591059718602667603752025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G016082P02LogArgument = N3.frac (22275246772374440415855508750268910239081) (6170817154591059718602667603752025000000) := rfl
  have hInt23 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22275246772374440415855508750268910239081 : Int) * 6170817154591059718602667603752025000000 = (22275246772374440415855508750268910239081 : Int) * 6170817154591059718602667603752025000000 := rfl
  have hBridge26 : ((q11EdgeS002G016082P02U ^ 2) + (q11EdgeS002G016082Y ^ 2)) = q11EdgeS002G016082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G016082P02AtanArgument_exact : q11EdgeS002G016082P02U / q11EdgeS002G016082Y = q11EdgeS002G016082P02AtanArgument := by
  have hBridge1 : q11EdgeS002G016082P02U = N3.frac (148658207298149045741) (78554548910875045000) := rfl
  have hBridge2 : q11EdgeS002G016082Y = N3.frac (2653180546250000) (15710909782175009) := rfl
  have hInt3 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2653180546250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (148658207298149045741 : Int) * 15710909782175009 * (13265902731250000000 : Int) = (148658207298149045741 : Int) * 78554548910875045000 * (2653180546250000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G016082P02U / q11EdgeS002G016082Y) = N3.frac (148658207298149045741) (13265902731250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G016082P02AtanArgument = N3.frac (148658207298149045741) (13265902731250000000) := rfl
  have hInt10 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (148658207298149045741 : Int) * 13265902731250000000 = (148658207298149045741 : Int) * 13265902731250000000 := rfl
  have hBridge13 : (q11EdgeS002G016082P02U / q11EdgeS002G016082Y) = q11EdgeS002G016082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G016082P02LogK : Int := 2
def q11EdgeS002G016082P02LogDown : Rat := ((992246740757 : Rat) / 1099511627776)
def q11EdgeS002G016082P02LogUp : Rat := ((496123370379 : Rat) / 549755813888)
def q11EdgeS002G016082P02LogY : Rat := ((-107264887019 : Rat) / 2091758368533)
theorem q11EdgeS002G016082P02LogK_exact : logRed q11EdgeS002G016082P02LogArgument = q11EdgeS002G016082P02LogK := by
  have hBridge1 : q11EdgeS002G016082P02LogArgument = N3.frac (22275246772374440415855508750268910239081) (6170817154591059718602667603752025000000) := rfl
  have hInt2 : (6170817154591059718602667603752025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (262381308101892245225845002346504855321 : Int) * 22275246772374440415855508750268910239081 + (-947136860485275756469218511730727498937 : Int) * 6170817154591059718602667603752025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G016082P02LogArgument.num = (22275246772374440415855508750268910239081 : Int) ∧ q11EdgeS002G016082P02LogArgument.den = (6170817154591059718602667603752025000000 : Nat) := N3.canonical hInt2 (262381308101892245225845002346504855321) (-947136860485275756469218511730727498937) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 22275246772374440415855508750268910239081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (22275246772374440415855508750268910239081 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 22275246772374440415855508750268910239081 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6170817154591059718602667603752025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6170817154591059718602667603752025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6170817154591059718602667603752025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24683268618364238874410670415008100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22275246772374440415855508750268910239081 : Int) * 1 * (24683268618364238874410670415008100000000 : Int) = (22275246772374440415855508750268910239081 : Int) * 6170817154591059718602667603752025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G016082P02LogArgument / pow2z (2 : Int)) = N3.frac (22275246772374440415855508750268910239081) (24683268618364238874410670415008100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (24683268618364238874410670415008100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24683268618364238874410670415008099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (22275246772374440415855508750268910239081 : Int) * 3 ≤ (4 : Int) * 24683268618364238874410670415008100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31907334156333634250076155409225669282757 rfl
  have hBridge42 : (q11EdgeS002G016082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (24683268618364238874410670415008100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24683268618364238874410670415008099999999 rfl
  have hInt45 : (2 : Int) * 24683268618364238874410670415008100000000 ≤ (22275246772374440415855508750268910239081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17459203080394843498745185420790530717243 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G016082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G016082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G016082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 22275246772374440415855508750268910239081 : Int) - (Nat.log2 6170817154591059718602667603752025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G016082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G016082P02LogDown_exact : rdn (q11EdgeS002G016082P02LogArgument / pow2z q11EdgeS002G016082P02LogK) = q11EdgeS002G016082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G016082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G016082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G016082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P02LogArgument = N3.frac (22275246772374440415855508750268910239081) (6170817154591059718602667603752025000000) := rfl
  have hInt10 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24683268618364238874410670415008100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22275246772374440415855508750268910239081 : Int) * 1 * (24683268618364238874410670415008100000000 : Int) = (22275246772374440415855508750268910239081 : Int) * 6170817154591059718602667603752025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P02LogArgument / pow2z q11EdgeS002G016082P02LogK) = N3.frac (22275246772374440415855508750268910239081) (24683268618364238874410670415008100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24683268618364238874410670415008100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (992246740757 : Int) * 24683268618364238874410670415008100000000 ≤ (22275246772374440415855508750268910239081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4056630397426817189669171942451940313856 rfl
  have hInt18 : (22275246772374440415855508750268910239081 : Int) * 1099511627776 < ((992246740757 : Int)+1) * 24683268618364238874410670415008100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20626638220937421684741498472556159686143 rfl
  have hBridge19 : (rdn (q11EdgeS002G016082P02LogArgument / pow2z q11EdgeS002G016082P02LogK)) = N3.frac (992246740757) 1099511627776 := root129_rdn_cert (992246740757 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G016082P02LogDown = N3.frac (992246740757) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (992246740757 : Int) * 1099511627776 = (992246740757 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G016082P02LogArgument / pow2z q11EdgeS002G016082P02LogK)) = q11EdgeS002G016082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G016082P02LogUp_exact : rup (q11EdgeS002G016082P02LogArgument / pow2z q11EdgeS002G016082P02LogK) = q11EdgeS002G016082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G016082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G016082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G016082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P02LogArgument = N3.frac (22275246772374440415855508750268910239081) (6170817154591059718602667603752025000000) := rfl
  have hInt10 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24683268618364238874410670415008100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22275246772374440415855508750268910239081 : Int) * 1 * (24683268618364238874410670415008100000000 : Int) = (22275246772374440415855508750268910239081 : Int) * 6170817154591059718602667603752025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P02LogArgument / pow2z q11EdgeS002G016082P02LogK) = N3.frac (22275246772374440415855508750268910239081) (24683268618364238874410670415008100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24683268618364238874410670415008100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((992246740758 : Int)-1) * 24683268618364238874410670415008100000000 < (22275246772374440415855508750268910239081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4056630397426817189669171942451940313855 rfl
  have hInt18 : (22275246772374440415855508750268910239081 : Int) * 1099511627776 ≤ (992246740758 : Int) * 24683268618364238874410670415008100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20626638220937421684741498472556159686144 rfl
  have hBridge19 : (rup (q11EdgeS002G016082P02LogArgument / pow2z q11EdgeS002G016082P02LogK)) = N3.frac (992246740758) 1099511627776 := root129_rup_cert (992246740758 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G016082P02LogUp = N3.frac (496123370379) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (992246740758 : Int) * 549755813888 = (496123370379 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G016082P02LogArgument / pow2z q11EdgeS002G016082P02LogK)) = q11EdgeS002G016082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G016082P02LogY_exact : logCoordinate q11EdgeS002G016082P02LogDown = q11EdgeS002G016082P02LogY := by
  have hBridge1 : q11EdgeS002G016082P02LogDown = N3.frac (992246740757) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((992246740757 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-107264887019 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G016082P02LogDown - (1 : Rat)) = N3.frac (-107264887019) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((992246740757 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2091758368533 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G016082P02LogDown + (1 : Rat)) = N3.frac (2091758368533) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2091758368533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2091758368533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-107264887019 : Int) * 1099511627776 * (2091758368533 : Int) = (-107264887019 : Int) * 1099511627776 * (2091758368533 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G016082P02LogDown - (1 : Rat)) / (q11EdgeS002G016082P02LogDown + (1 : Rat))) = N3.frac (-107264887019) (2091758368533) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G016082P02LogDown = ((q11EdgeS002G016082P02LogDown - (1 : Rat)) / (q11EdgeS002G016082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G016082P02LogDown = N3.frac (-107264887019) (2091758368533) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G016082P02LogY = N3.frac (-107264887019) (2091758368533) := rfl
  have hInt23 : (2091758368533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2091758368533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-107264887019 : Int) * 2091758368533 = (-107264887019 : Int) * 2091758368533 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G016082P02LogDown = q11EdgeS002G016082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G016082P02LogH0 : Rat := ((205985066718432044837159165590414910655543019597781787358224372262230585440960824094825229222571550224833203538217089370068836 : Rat) / 205804386143199565250817662310943942422338171326183782986840923603502426480013907465648941608203468787287849229586199575995955)
def q11EdgeS002G016082P02LogH1 : Rat := ((15703494445171843938102799369523135814506913630388202552078513151530287096659129578290557668009771321 : Rat) / 47036131513966181849674670656081777143292767409864025906359537114116640496548012080395517298842827595)
def q11EdgeS002G016082P02LogH2 : Rat := ((2154047117288451224755552121786249419195569313509666513555695770250973636896 : Rat) / 10750002510926695683995652305449522320677098060680802036734887748732286424355)
def q11EdgeS002G016082P02LogH3 : Rat := ((70340707861600803936069590764819431411235261202605 : Rat) / 491377799429006628405166600555944555748320957480639)
def q11EdgeS002G016082P02LogH4 : Rat := ((1786427244425592807505564 : Rat) / 16043327931868738763430993)
def q11EdgeS002G016082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G016082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G016082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G016082P02LogP1 : Rat := ((11505755987198834706361 : Rat) / 4375453072327837844572089)
def q11EdgeS002G016082P02LogP2 : Rat := ((132382420836961831395312460707067665093862321 : Rat) / 19144589588143115392409088333348489184999517823921)
def q11EdgeS002G016082P02LogP3 : Rat := ((1523159831144749362241576542116897784904351466425761831099396923881 : Rat) / 83766253331896330005160927055450823278003361511798457429103021418693140969)
def q11EdgeS002G016082P02LogP4 : Rat := ((17525105346654466075991987621708500235027799227578146741505875052925569290711065303507041 : Rat) / 366515310498437780646815615501935925791891694102836565504100289200908886986088405821263771159814241)
def q11EdgeS002G016082P02LogP5 : Rat := ((201639585768559932649680840418451570518513164467510689327533326706400200369086994006881402796920784840730987801 : Rat) / 1603670541375581027928449316708654096797440296048185321975383820287031894649459019212848895648338717823022201788983373319449)
def q11EdgeS002G016082P02LogP6 : Rat := ((2320015871212901389279427391998019969347906054800724630287973964531259882182730854118247795704652295884456912716564120699005308102161 : Rat) / 7016785197263433008122776913777562881757342481462999272020411862448755570584915180618268292539540394484875504437197617486794164857480992486906258961)
theorem q11EdgeS002G016082P02LogH6_exact : hsum (q11EdgeS002G016082P02LogY ^ 2) 6 0 = q11EdgeS002G016082P02LogH6 := by
  have hBridge1 : q11EdgeS002G016082P02LogY = N3.frac (-107264887019) (2091758368533) := rfl
  have hInt2 : (2091758368533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2091758368533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4375453072327837844572089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-107264887019 : Int) * (-107264887019 : Int) * (4375453072327837844572089 : Int) = (11505755987198834706361 : Int) * 2091758368533 * 2091758368533 := rfl
  have hBridge6 : (q11EdgeS002G016082P02LogY * q11EdgeS002G016082P02LogY) = N3.frac (11505755987198834706361) (4375453072327837844572089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P02LogY ^ 2) = (q11EdgeS002G016082P02LogY * q11EdgeS002G016082P02LogY) := pow_two q11EdgeS002G016082P02LogY
  have hBridge8 : (q11EdgeS002G016082P02LogY ^ 2) = N3.frac (11505755987198834706361) (4375453072327837844572089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G016082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G016082P02LogH5_exact : hsum (q11EdgeS002G016082P02LogY ^ 2) 5 1 = q11EdgeS002G016082P02LogH5 := by
  have hBridge1 : q11EdgeS002G016082P02LogY = N3.frac (-107264887019) (2091758368533) := rfl
  have hInt2 : (2091758368533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2091758368533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4375453072327837844572089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-107264887019 : Int) * (-107264887019 : Int) * (4375453072327837844572089 : Int) = (11505755987198834706361 : Int) * 2091758368533 * 2091758368533 := rfl
  have hBridge6 : (q11EdgeS002G016082P02LogY * q11EdgeS002G016082P02LogY) = N3.frac (11505755987198834706361) (4375453072327837844572089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P02LogY ^ 2) = (q11EdgeS002G016082P02LogY * q11EdgeS002G016082P02LogY) := pow_two q11EdgeS002G016082P02LogY
  have hBridge8 : (q11EdgeS002G016082P02LogY ^ 2) = N3.frac (11505755987198834706361) (4375453072327837844572089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4375453072327837844572089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11505755987198834706361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4375453072327837844572089 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G016082P02LogY ^ 2) * q11EdgeS002G016082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G016082P02LogY ^ 2) * q11EdgeS002G016082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G016082P02LogY ^ 2) * q11EdgeS002G016082P02LogH6)) = q11EdgeS002G016082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082P02LogY ^ 2) 5 0 q11EdgeS002G016082P02LogH6 q11EdgeS002G016082P02LogH5 q11EdgeS002G016082P02LogH6_exact hBridge32
theorem q11EdgeS002G016082P02LogH4_exact : hsum (q11EdgeS002G016082P02LogY ^ 2) 4 2 = q11EdgeS002G016082P02LogH4 := by
  have hBridge1 : q11EdgeS002G016082P02LogY = N3.frac (-107264887019) (2091758368533) := rfl
  have hInt2 : (2091758368533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2091758368533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4375453072327837844572089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-107264887019 : Int) * (-107264887019 : Int) * (4375453072327837844572089 : Int) = (11505755987198834706361 : Int) * 2091758368533 * 2091758368533 := rfl
  have hBridge6 : (q11EdgeS002G016082P02LogY * q11EdgeS002G016082P02LogY) = N3.frac (11505755987198834706361) (4375453072327837844572089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P02LogY ^ 2) = (q11EdgeS002G016082P02LogY * q11EdgeS002G016082P02LogY) := pow_two q11EdgeS002G016082P02LogY
  have hBridge8 : (q11EdgeS002G016082P02LogY ^ 2) = N3.frac (11505755987198834706361) (4375453072327837844572089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P02LogH4 = N3.frac (1786427244425592807505564) (16043327931868738763430993) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4375453072327837844572089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48129983795606216290292979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11505755987198834706361 : Int) * (1 : Int) * (48129983795606216290292979 : Int) = (11505755987198834706361 : Int) * 4375453072327837844572089 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G016082P02LogY ^ 2) * q11EdgeS002G016082P02LogH5) = N3.frac (11505755987198834706361) (48129983795606216290292979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48129983795606216290292979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16043327931868738763430993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48129983795606216290292979 + (11505755987198834706361 : Int) * 9) * (16043327931868738763430993 : Int) = (1786427244425592807505564 : Int) * 9 * 48129983795606216290292979 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G016082P02LogY ^ 2) * q11EdgeS002G016082P02LogH5)) = N3.frac (1786427244425592807505564) (16043327931868738763430993) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16043327931868738763430993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16043327931868738763430993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1786427244425592807505564 : Int) * 16043327931868738763430993 = (1786427244425592807505564 : Int) * 16043327931868738763430993 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G016082P02LogY ^ 2) * q11EdgeS002G016082P02LogH5)) = q11EdgeS002G016082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082P02LogY ^ 2) 4 1 q11EdgeS002G016082P02LogH5 q11EdgeS002G016082P02LogH4 q11EdgeS002G016082P02LogH5_exact hBridge32
theorem q11EdgeS002G016082P02LogH3_exact : hsum (q11EdgeS002G016082P02LogY ^ 2) 3 3 = q11EdgeS002G016082P02LogH3 := by
  have hBridge1 : q11EdgeS002G016082P02LogY = N3.frac (-107264887019) (2091758368533) := rfl
  have hInt2 : (2091758368533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2091758368533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4375453072327837844572089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-107264887019 : Int) * (-107264887019 : Int) * (4375453072327837844572089 : Int) = (11505755987198834706361 : Int) * 2091758368533 * 2091758368533 := rfl
  have hBridge6 : (q11EdgeS002G016082P02LogY * q11EdgeS002G016082P02LogY) = N3.frac (11505755987198834706361) (4375453072327837844572089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P02LogY ^ 2) = (q11EdgeS002G016082P02LogY * q11EdgeS002G016082P02LogY) := pow_two q11EdgeS002G016082P02LogY
  have hBridge8 : (q11EdgeS002G016082P02LogY ^ 2) = N3.frac (11505755987198834706361) (4375453072327837844572089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P02LogH3 = N3.frac (70340707861600803936069590764819431411235261202605) (491377799429006628405166600555944555748320957480639) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082P02LogH4 = N3.frac (1786427244425592807505564) (16043327931868738763430993) := rfl
  have hInt19 : (4375453072327837844572089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16043327931868738763430993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (70196828489858089772166657222277793678331565354377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11505755987198834706361 : Int) * (1786427244425592807505564 : Int) * (70196828489858089772166657222277793678331565354377 : Int) = (20554195963244880557561934648805390414813692604 : Int) * 4375453072327837844572089 * 16043327931868738763430993 := rfl
  have hBridge23 : ((q11EdgeS002G016082P02LogY ^ 2) * q11EdgeS002G016082P02LogH4) = N3.frac (20554195963244880557561934648805390414813692604) (70196828489858089772166657222277793678331565354377) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70196828489858089772166657222277793678331565354377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (491377799429006628405166600555944555748320957480639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 70196828489858089772166657222277793678331565354377 + (20554195963244880557561934648805390414813692604 : Int) * 7) * (491377799429006628405166600555944555748320957480639 : Int) = (70340707861600803936069590764819431411235261202605 : Int) * 7 * 70196828489858089772166657222277793678331565354377 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G016082P02LogY ^ 2) * q11EdgeS002G016082P02LogH4)) = N3.frac (70340707861600803936069590764819431411235261202605) (491377799429006628405166600555944555748320957480639) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (491377799429006628405166600555944555748320957480639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (491377799429006628405166600555944555748320957480639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (70340707861600803936069590764819431411235261202605 : Int) * 491377799429006628405166600555944555748320957480639 = (70340707861600803936069590764819431411235261202605 : Int) * 491377799429006628405166600555944555748320957480639 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G016082P02LogY ^ 2) * q11EdgeS002G016082P02LogH4)) = q11EdgeS002G016082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082P02LogY ^ 2) 3 2 q11EdgeS002G016082P02LogH4 q11EdgeS002G016082P02LogH3 q11EdgeS002G016082P02LogH4_exact hBridge32
theorem q11EdgeS002G016082P02LogH2_exact : hsum (q11EdgeS002G016082P02LogY ^ 2) 2 4 = q11EdgeS002G016082P02LogH2 := by
  have hBridge1 : q11EdgeS002G016082P02LogY = N3.frac (-107264887019) (2091758368533) := rfl
  have hInt2 : (2091758368533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2091758368533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4375453072327837844572089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-107264887019 : Int) * (-107264887019 : Int) * (4375453072327837844572089 : Int) = (11505755987198834706361 : Int) * 2091758368533 * 2091758368533 := rfl
  have hBridge6 : (q11EdgeS002G016082P02LogY * q11EdgeS002G016082P02LogY) = N3.frac (11505755987198834706361) (4375453072327837844572089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P02LogY ^ 2) = (q11EdgeS002G016082P02LogY * q11EdgeS002G016082P02LogY) := pow_two q11EdgeS002G016082P02LogY
  have hBridge8 : (q11EdgeS002G016082P02LogY ^ 2) = N3.frac (11505755987198834706361) (4375453072327837844572089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P02LogH2 = N3.frac (2154047117288451224755552121786249419195569313509666513555695770250973636896) (10750002510926695683995652305449522320677098060680802036734887748732286424355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082P02LogH3 = N3.frac (70340707861600803936069590764819431411235261202605) (491377799429006628405166600555944555748320957480639) := rfl
  have hInt19 : (4375453072327837844572089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (491377799429006628405166600555944555748320957480639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2150000502185339136799130461089904464135419612136160407346977549746457284871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11505755987198834706361 : Int) * (70340707861600803936069590764819431411235261202605 : Int) * (2150000502185339136799130461089904464135419612136160407346977549746457284871 : Int) = (809323020622417591284332139268991012029940274701221241743644100903270405 : Int) * 4375453072327837844572089 * 491377799429006628405166600555944555748320957480639 := rfl
  have hBridge23 : ((q11EdgeS002G016082P02LogY ^ 2) * q11EdgeS002G016082P02LogH3) = N3.frac (809323020622417591284332139268991012029940274701221241743644100903270405) (2150000502185339136799130461089904464135419612136160407346977549746457284871) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2150000502185339136799130461089904464135419612136160407346977549746457284871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10750002510926695683995652305449522320677098060680802036734887748732286424355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2150000502185339136799130461089904464135419612136160407346977549746457284871 + (809323020622417591284332139268991012029940274701221241743644100903270405 : Int) * 5) * (10750002510926695683995652305449522320677098060680802036734887748732286424355 : Int) = (2154047117288451224755552121786249419195569313509666513555695770250973636896 : Int) * 5 * 2150000502185339136799130461089904464135419612136160407346977549746457284871 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G016082P02LogY ^ 2) * q11EdgeS002G016082P02LogH3)) = N3.frac (2154047117288451224755552121786249419195569313509666513555695770250973636896) (10750002510926695683995652305449522320677098060680802036734887748732286424355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10750002510926695683995652305449522320677098060680802036734887748732286424355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10750002510926695683995652305449522320677098060680802036734887748732286424355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2154047117288451224755552121786249419195569313509666513555695770250973636896 : Int) * 10750002510926695683995652305449522320677098060680802036734887748732286424355 = (2154047117288451224755552121786249419195569313509666513555695770250973636896 : Int) * 10750002510926695683995652305449522320677098060680802036734887748732286424355 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G016082P02LogY ^ 2) * q11EdgeS002G016082P02LogH3)) = q11EdgeS002G016082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082P02LogY ^ 2) 2 3 q11EdgeS002G016082P02LogH3 q11EdgeS002G016082P02LogH2 q11EdgeS002G016082P02LogH3_exact hBridge32
theorem q11EdgeS002G016082P02LogH1_exact : hsum (q11EdgeS002G016082P02LogY ^ 2) 1 5 = q11EdgeS002G016082P02LogH1 := by
  have hBridge1 : q11EdgeS002G016082P02LogY = N3.frac (-107264887019) (2091758368533) := rfl
  have hInt2 : (2091758368533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2091758368533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4375453072327837844572089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-107264887019 : Int) * (-107264887019 : Int) * (4375453072327837844572089 : Int) = (11505755987198834706361 : Int) * 2091758368533 * 2091758368533 := rfl
  have hBridge6 : (q11EdgeS002G016082P02LogY * q11EdgeS002G016082P02LogY) = N3.frac (11505755987198834706361) (4375453072327837844572089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P02LogY ^ 2) = (q11EdgeS002G016082P02LogY * q11EdgeS002G016082P02LogY) := pow_two q11EdgeS002G016082P02LogY
  have hBridge8 : (q11EdgeS002G016082P02LogY ^ 2) = N3.frac (11505755987198834706361) (4375453072327837844572089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P02LogH1 = N3.frac (15703494445171843938102799369523135814506913630388202552078513151530287096659129578290557668009771321) (47036131513966181849674670656081777143292767409864025906359537114116640496548012080395517298842827595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082P02LogH2 = N3.frac (2154047117288451224755552121786249419195569313509666513555695770250973636896) (10750002510926695683995652305449522320677098060680802036734887748732286424355) := rfl
  have hInt19 : (4375453072327837844572089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10750002510926695683995652305449522320677098060680802036734887748732286424355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47036131513966181849674670656081777143292767409864025906359537114116640496548012080395517298842827595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11505755987198834706361 : Int) * (2154047117288451224755552121786249419195569313509666513555695770250973636896 : Int) * (47036131513966181849674670656081777143292767409864025906359537114116640496548012080395517298842827595 : Int) = (24783940516449988211242484162543433409324493766860583292000780158073597809792218158718568395495456 : Int) * 4375453072327837844572089 * 10750002510926695683995652305449522320677098060680802036734887748732286424355 := rfl
  have hBridge23 : ((q11EdgeS002G016082P02LogY ^ 2) * q11EdgeS002G016082P02LogH2) = N3.frac (24783940516449988211242484162543433409324493766860583292000780158073597809792218158718568395495456) (47036131513966181849674670656081777143292767409864025906359537114116640496548012080395517298842827595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47036131513966181849674670656081777143292767409864025906359537114116640496548012080395517298842827595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (47036131513966181849674670656081777143292767409864025906359537114116640496548012080395517298842827595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47036131513966181849674670656081777143292767409864025906359537114116640496548012080395517298842827595 + (24783940516449988211242484162543433409324493766860583292000780158073597809792218158718568395495456 : Int) * 3) * (47036131513966181849674670656081777143292767409864025906359537114116640496548012080395517298842827595 : Int) = (15703494445171843938102799369523135814506913630388202552078513151530287096659129578290557668009771321 : Int) * 3 * 47036131513966181849674670656081777143292767409864025906359537114116640496548012080395517298842827595 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G016082P02LogY ^ 2) * q11EdgeS002G016082P02LogH2)) = N3.frac (15703494445171843938102799369523135814506913630388202552078513151530287096659129578290557668009771321) (47036131513966181849674670656081777143292767409864025906359537114116640496548012080395517298842827595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47036131513966181849674670656081777143292767409864025906359537114116640496548012080395517298842827595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47036131513966181849674670656081777143292767409864025906359537114116640496548012080395517298842827595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15703494445171843938102799369523135814506913630388202552078513151530287096659129578290557668009771321 : Int) * 47036131513966181849674670656081777143292767409864025906359537114116640496548012080395517298842827595 = (15703494445171843938102799369523135814506913630388202552078513151530287096659129578290557668009771321 : Int) * 47036131513966181849674670656081777143292767409864025906359537114116640496548012080395517298842827595 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G016082P02LogY ^ 2) * q11EdgeS002G016082P02LogH2)) = q11EdgeS002G016082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082P02LogY ^ 2) 1 4 q11EdgeS002G016082P02LogH2 q11EdgeS002G016082P02LogH1 q11EdgeS002G016082P02LogH2_exact hBridge32
theorem q11EdgeS002G016082P02LogH0_exact : hsum (q11EdgeS002G016082P02LogY ^ 2) 0 6 = q11EdgeS002G016082P02LogH0 := by
  have hBridge1 : q11EdgeS002G016082P02LogY = N3.frac (-107264887019) (2091758368533) := rfl
  have hInt2 : (2091758368533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2091758368533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4375453072327837844572089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-107264887019 : Int) * (-107264887019 : Int) * (4375453072327837844572089 : Int) = (11505755987198834706361 : Int) * 2091758368533 * 2091758368533 := rfl
  have hBridge6 : (q11EdgeS002G016082P02LogY * q11EdgeS002G016082P02LogY) = N3.frac (11505755987198834706361) (4375453072327837844572089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P02LogY ^ 2) = (q11EdgeS002G016082P02LogY * q11EdgeS002G016082P02LogY) := pow_two q11EdgeS002G016082P02LogY
  have hBridge8 : (q11EdgeS002G016082P02LogY ^ 2) = N3.frac (11505755987198834706361) (4375453072327837844572089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P02LogH0 = N3.frac (205985066718432044837159165590414910655543019597781787358224372262230585440960824094825229222571550224833203538217089370068836) (205804386143199565250817662310943942422338171326183782986840923603502426480013907465648941608203468787287849229586199575995955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082P02LogH1 = N3.frac (15703494445171843938102799369523135814506913630388202552078513151530287096659129578290557668009771321) (47036131513966181849674670656081777143292767409864025906359537114116640496548012080395517298842827595) := rfl
  have hInt19 : (4375453072327837844572089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47036131513966181849674670656081777143292767409864025906359537114116640496548012080395517298842827595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (205804386143199565250817662310943942422338171326183782986840923603502426480013907465648941608203468787287849229586199575995955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11505755987198834706361 : Int) * (15703494445171843938102799369523135814506913630388202552078513151530287096659129578290557668009771321 : Int) * (205804386143199565250817662310943942422338171326183782986840923603502426480013907465648941608203468787287849229586199575995955 : Int) = (180680575232479586341503279470968233204848271598004371383448658728158960946916629176287614368081437545354308630889794072881 : Int) * 4375453072327837844572089 * 47036131513966181849674670656081777143292767409864025906359537114116640496548012080395517298842827595 := rfl
  have hBridge23 : ((q11EdgeS002G016082P02LogY ^ 2) * q11EdgeS002G016082P02LogH1) = N3.frac (180680575232479586341503279470968233204848271598004371383448658728158960946916629176287614368081437545354308630889794072881) (205804386143199565250817662310943942422338171326183782986840923603502426480013907465648941608203468787287849229586199575995955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (205804386143199565250817662310943942422338171326183782986840923603502426480013907465648941608203468787287849229586199575995955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (205804386143199565250817662310943942422338171326183782986840923603502426480013907465648941608203468787287849229586199575995955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 205804386143199565250817662310943942422338171326183782986840923603502426480013907465648941608203468787287849229586199575995955 + (180680575232479586341503279470968233204848271598004371383448658728158960946916629176287614368081437545354308630889794072881 : Int) * 1) * (205804386143199565250817662310943942422338171326183782986840923603502426480013907465648941608203468787287849229586199575995955 : Int) = (205985066718432044837159165590414910655543019597781787358224372262230585440960824094825229222571550224833203538217089370068836 : Int) * 1 * 205804386143199565250817662310943942422338171326183782986840923603502426480013907465648941608203468787287849229586199575995955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G016082P02LogY ^ 2) * q11EdgeS002G016082P02LogH1)) = N3.frac (205985066718432044837159165590414910655543019597781787358224372262230585440960824094825229222571550224833203538217089370068836) (205804386143199565250817662310943942422338171326183782986840923603502426480013907465648941608203468787287849229586199575995955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (205804386143199565250817662310943942422338171326183782986840923603502426480013907465648941608203468787287849229586199575995955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (205804386143199565250817662310943942422338171326183782986840923603502426480013907465648941608203468787287849229586199575995955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (205985066718432044837159165590414910655543019597781787358224372262230585440960824094825229222571550224833203538217089370068836 : Int) * 205804386143199565250817662310943942422338171326183782986840923603502426480013907465648941608203468787287849229586199575995955 = (205985066718432044837159165590414910655543019597781787358224372262230585440960824094825229222571550224833203538217089370068836 : Int) * 205804386143199565250817662310943942422338171326183782986840923603502426480013907465648941608203468787287849229586199575995955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G016082P02LogY ^ 2) * q11EdgeS002G016082P02LogH1)) = q11EdgeS002G016082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082P02LogY ^ 2) 0 5 q11EdgeS002G016082P02LogH1 q11EdgeS002G016082P02LogH0 q11EdgeS002G016082P02LogH1_exact hBridge32
theorem q11EdgeS002G016082P02LogP0_exact : (q11EdgeS002G016082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G016082P02LogP0 := by
  have hBridge1 : q11EdgeS002G016082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G016082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G016082P02LogP1_exact : (q11EdgeS002G016082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G016082P02LogP1 := by
  have hBridge1 : q11EdgeS002G016082P02LogP1 = N3.frac (11505755987198834706361) (4375453072327837844572089) := rfl
  have hBridge2 : q11EdgeS002G016082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G016082P02LogY = N3.frac (-107264887019) (2091758368533) := rfl
  have hInt4 : (2091758368533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2091758368533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4375453072327837844572089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-107264887019 : Int) * (-107264887019 : Int) * (4375453072327837844572089 : Int) = (11505755987198834706361 : Int) * 2091758368533 * 2091758368533 := rfl
  have hBridge8 : (q11EdgeS002G016082P02LogY * q11EdgeS002G016082P02LogY) = N3.frac (11505755987198834706361) (4375453072327837844572089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P02LogY ^ 2) = (q11EdgeS002G016082P02LogY * q11EdgeS002G016082P02LogY) := pow_two q11EdgeS002G016082P02LogY
  have hBridge10 : (q11EdgeS002G016082P02LogY ^ 2) = N3.frac (11505755987198834706361) (4375453072327837844572089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4375453072327837844572089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4375453072327837844572089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (11505755987198834706361 : Int) * (4375453072327837844572089 : Int) = (11505755987198834706361 : Int) * 1 * 4375453072327837844572089 := rfl
  have hBridge15 : (q11EdgeS002G016082P02LogP0 * (q11EdgeS002G016082P02LogY ^ 2)) = N3.frac (11505755987198834706361) (4375453072327837844572089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4375453072327837844572089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4375453072327837844572089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11505755987198834706361 : Int) * 4375453072327837844572089 = (11505755987198834706361 : Int) * 4375453072327837844572089 := rfl
  have hBridge19 : (q11EdgeS002G016082P02LogP0 * (q11EdgeS002G016082P02LogY ^ 2)) = q11EdgeS002G016082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P02LogY ^ 2) 0 q11EdgeS002G016082P02LogP0 q11EdgeS002G016082P02LogP1 q11EdgeS002G016082P02LogP0_exact hBridge19
theorem q11EdgeS002G016082P02LogP2_exact : (q11EdgeS002G016082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G016082P02LogP2 := by
  have hBridge1 : q11EdgeS002G016082P02LogP2 = N3.frac (132382420836961831395312460707067665093862321) (19144589588143115392409088333348489184999517823921) := rfl
  have hBridge2 : q11EdgeS002G016082P02LogP1 = N3.frac (11505755987198834706361) (4375453072327837844572089) := rfl
  have hBridge3 : q11EdgeS002G016082P02LogY = N3.frac (-107264887019) (2091758368533) := rfl
  have hInt4 : (2091758368533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2091758368533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4375453072327837844572089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-107264887019 : Int) * (-107264887019 : Int) * (4375453072327837844572089 : Int) = (11505755987198834706361 : Int) * 2091758368533 * 2091758368533 := rfl
  have hBridge8 : (q11EdgeS002G016082P02LogY * q11EdgeS002G016082P02LogY) = N3.frac (11505755987198834706361) (4375453072327837844572089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P02LogY ^ 2) = (q11EdgeS002G016082P02LogY * q11EdgeS002G016082P02LogY) := pow_two q11EdgeS002G016082P02LogY
  have hBridge10 : (q11EdgeS002G016082P02LogY ^ 2) = N3.frac (11505755987198834706361) (4375453072327837844572089) := hBridge9.trans hBridge8
  have hInt11 : (4375453072327837844572089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4375453072327837844572089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19144589588143115392409088333348489184999517823921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11505755987198834706361 : Int) * (11505755987198834706361 : Int) * (19144589588143115392409088333348489184999517823921 : Int) = (132382420836961831395312460707067665093862321 : Int) * 4375453072327837844572089 * 4375453072327837844572089 := rfl
  have hBridge15 : (q11EdgeS002G016082P02LogP1 * (q11EdgeS002G016082P02LogY ^ 2)) = N3.frac (132382420836961831395312460707067665093862321) (19144589588143115392409088333348489184999517823921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19144589588143115392409088333348489184999517823921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19144589588143115392409088333348489184999517823921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (132382420836961831395312460707067665093862321 : Int) * 19144589588143115392409088333348489184999517823921 = (132382420836961831395312460707067665093862321 : Int) * 19144589588143115392409088333348489184999517823921 := rfl
  have hBridge19 : (q11EdgeS002G016082P02LogP1 * (q11EdgeS002G016082P02LogY ^ 2)) = q11EdgeS002G016082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P02LogY ^ 2) 1 q11EdgeS002G016082P02LogP1 q11EdgeS002G016082P02LogP2 q11EdgeS002G016082P02LogP1_exact hBridge19
theorem q11EdgeS002G016082P02LogP3_exact : (q11EdgeS002G016082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G016082P02LogP3 := by
  have hBridge1 : q11EdgeS002G016082P02LogP3 = N3.frac (1523159831144749362241576542116897784904351466425761831099396923881) (83766253331896330005160927055450823278003361511798457429103021418693140969) := rfl
  have hBridge2 : q11EdgeS002G016082P02LogP2 = N3.frac (132382420836961831395312460707067665093862321) (19144589588143115392409088333348489184999517823921) := rfl
  have hBridge3 : q11EdgeS002G016082P02LogY = N3.frac (-107264887019) (2091758368533) := rfl
  have hInt4 : (2091758368533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2091758368533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4375453072327837844572089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-107264887019 : Int) * (-107264887019 : Int) * (4375453072327837844572089 : Int) = (11505755987198834706361 : Int) * 2091758368533 * 2091758368533 := rfl
  have hBridge8 : (q11EdgeS002G016082P02LogY * q11EdgeS002G016082P02LogY) = N3.frac (11505755987198834706361) (4375453072327837844572089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P02LogY ^ 2) = (q11EdgeS002G016082P02LogY * q11EdgeS002G016082P02LogY) := pow_two q11EdgeS002G016082P02LogY
  have hBridge10 : (q11EdgeS002G016082P02LogY ^ 2) = N3.frac (11505755987198834706361) (4375453072327837844572089) := hBridge9.trans hBridge8
  have hInt11 : (19144589588143115392409088333348489184999517823921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4375453072327837844572089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (83766253331896330005160927055450823278003361511798457429103021418693140969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (132382420836961831395312460707067665093862321 : Int) * (11505755987198834706361 : Int) * (83766253331896330005160927055450823278003361511798457429103021418693140969 : Int) = (1523159831144749362241576542116897784904351466425761831099396923881 : Int) * 19144589588143115392409088333348489184999517823921 * 4375453072327837844572089 := rfl
  have hBridge15 : (q11EdgeS002G016082P02LogP2 * (q11EdgeS002G016082P02LogY ^ 2)) = N3.frac (1523159831144749362241576542116897784904351466425761831099396923881) (83766253331896330005160927055450823278003361511798457429103021418693140969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (83766253331896330005160927055450823278003361511798457429103021418693140969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (83766253331896330005160927055450823278003361511798457429103021418693140969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1523159831144749362241576542116897784904351466425761831099396923881 : Int) * 83766253331896330005160927055450823278003361511798457429103021418693140969 = (1523159831144749362241576542116897784904351466425761831099396923881 : Int) * 83766253331896330005160927055450823278003361511798457429103021418693140969 := rfl
  have hBridge19 : (q11EdgeS002G016082P02LogP2 * (q11EdgeS002G016082P02LogY ^ 2)) = q11EdgeS002G016082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P02LogY ^ 2) 2 q11EdgeS002G016082P02LogP2 q11EdgeS002G016082P02LogP3 q11EdgeS002G016082P02LogP2_exact hBridge19
theorem q11EdgeS002G016082P02LogP4_exact : (q11EdgeS002G016082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G016082P02LogP4 := by
  have hBridge1 : q11EdgeS002G016082P02LogP4 = N3.frac (17525105346654466075991987621708500235027799227578146741505875052925569290711065303507041) (366515310498437780646815615501935925791891694102836565504100289200908886986088405821263771159814241) := rfl
  have hBridge2 : q11EdgeS002G016082P02LogP3 = N3.frac (1523159831144749362241576542116897784904351466425761831099396923881) (83766253331896330005160927055450823278003361511798457429103021418693140969) := rfl
  have hBridge3 : q11EdgeS002G016082P02LogY = N3.frac (-107264887019) (2091758368533) := rfl
  have hInt4 : (2091758368533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2091758368533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4375453072327837844572089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-107264887019 : Int) * (-107264887019 : Int) * (4375453072327837844572089 : Int) = (11505755987198834706361 : Int) * 2091758368533 * 2091758368533 := rfl
  have hBridge8 : (q11EdgeS002G016082P02LogY * q11EdgeS002G016082P02LogY) = N3.frac (11505755987198834706361) (4375453072327837844572089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P02LogY ^ 2) = (q11EdgeS002G016082P02LogY * q11EdgeS002G016082P02LogY) := pow_two q11EdgeS002G016082P02LogY
  have hBridge10 : (q11EdgeS002G016082P02LogY ^ 2) = N3.frac (11505755987198834706361) (4375453072327837844572089) := hBridge9.trans hBridge8
  have hInt11 : (83766253331896330005160927055450823278003361511798457429103021418693140969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4375453072327837844572089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (366515310498437780646815615501935925791891694102836565504100289200908886986088405821263771159814241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1523159831144749362241576542116897784904351466425761831099396923881 : Int) * (11505755987198834706361 : Int) * (366515310498437780646815615501935925791891694102836565504100289200908886986088405821263771159814241 : Int) = (17525105346654466075991987621708500235027799227578146741505875052925569290711065303507041 : Int) * 83766253331896330005160927055450823278003361511798457429103021418693140969 * 4375453072327837844572089 := rfl
  have hBridge15 : (q11EdgeS002G016082P02LogP3 * (q11EdgeS002G016082P02LogY ^ 2)) = N3.frac (17525105346654466075991987621708500235027799227578146741505875052925569290711065303507041) (366515310498437780646815615501935925791891694102836565504100289200908886986088405821263771159814241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (366515310498437780646815615501935925791891694102836565504100289200908886986088405821263771159814241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (366515310498437780646815615501935925791891694102836565504100289200908886986088405821263771159814241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17525105346654466075991987621708500235027799227578146741505875052925569290711065303507041 : Int) * 366515310498437780646815615501935925791891694102836565504100289200908886986088405821263771159814241 = (17525105346654466075991987621708500235027799227578146741505875052925569290711065303507041 : Int) * 366515310498437780646815615501935925791891694102836565504100289200908886986088405821263771159814241 := rfl
  have hBridge19 : (q11EdgeS002G016082P02LogP3 * (q11EdgeS002G016082P02LogY ^ 2)) = q11EdgeS002G016082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P02LogY ^ 2) 3 q11EdgeS002G016082P02LogP3 q11EdgeS002G016082P02LogP4 q11EdgeS002G016082P02LogP3_exact hBridge19
theorem q11EdgeS002G016082P02LogP5_exact : (q11EdgeS002G016082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G016082P02LogP5 := by
  have hBridge1 : q11EdgeS002G016082P02LogP5 = N3.frac (201639585768559932649680840418451570518513164467510689327533326706400200369086994006881402796920784840730987801) (1603670541375581027928449316708654096797440296048185321975383820287031894649459019212848895648338717823022201788983373319449) := rfl
  have hBridge2 : q11EdgeS002G016082P02LogP4 = N3.frac (17525105346654466075991987621708500235027799227578146741505875052925569290711065303507041) (366515310498437780646815615501935925791891694102836565504100289200908886986088405821263771159814241) := rfl
  have hBridge3 : q11EdgeS002G016082P02LogY = N3.frac (-107264887019) (2091758368533) := rfl
  have hInt4 : (2091758368533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2091758368533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4375453072327837844572089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-107264887019 : Int) * (-107264887019 : Int) * (4375453072327837844572089 : Int) = (11505755987198834706361 : Int) * 2091758368533 * 2091758368533 := rfl
  have hBridge8 : (q11EdgeS002G016082P02LogY * q11EdgeS002G016082P02LogY) = N3.frac (11505755987198834706361) (4375453072327837844572089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P02LogY ^ 2) = (q11EdgeS002G016082P02LogY * q11EdgeS002G016082P02LogY) := pow_two q11EdgeS002G016082P02LogY
  have hBridge10 : (q11EdgeS002G016082P02LogY ^ 2) = N3.frac (11505755987198834706361) (4375453072327837844572089) := hBridge9.trans hBridge8
  have hInt11 : (366515310498437780646815615501935925791891694102836565504100289200908886986088405821263771159814241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4375453072327837844572089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1603670541375581027928449316708654096797440296048185321975383820287031894649459019212848895648338717823022201788983373319449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17525105346654466075991987621708500235027799227578146741505875052925569290711065303507041 : Int) * (11505755987198834706361 : Int) * (1603670541375581027928449316708654096797440296048185321975383820287031894649459019212848895648338717823022201788983373319449 : Int) = (201639585768559932649680840418451570518513164467510689327533326706400200369086994006881402796920784840730987801 : Int) * 366515310498437780646815615501935925791891694102836565504100289200908886986088405821263771159814241 * 4375453072327837844572089 := rfl
  have hBridge15 : (q11EdgeS002G016082P02LogP4 * (q11EdgeS002G016082P02LogY ^ 2)) = N3.frac (201639585768559932649680840418451570518513164467510689327533326706400200369086994006881402796920784840730987801) (1603670541375581027928449316708654096797440296048185321975383820287031894649459019212848895648338717823022201788983373319449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1603670541375581027928449316708654096797440296048185321975383820287031894649459019212848895648338717823022201788983373319449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1603670541375581027928449316708654096797440296048185321975383820287031894649459019212848895648338717823022201788983373319449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (201639585768559932649680840418451570518513164467510689327533326706400200369086994006881402796920784840730987801 : Int) * 1603670541375581027928449316708654096797440296048185321975383820287031894649459019212848895648338717823022201788983373319449 = (201639585768559932649680840418451570518513164467510689327533326706400200369086994006881402796920784840730987801 : Int) * 1603670541375581027928449316708654096797440296048185321975383820287031894649459019212848895648338717823022201788983373319449 := rfl
  have hBridge19 : (q11EdgeS002G016082P02LogP4 * (q11EdgeS002G016082P02LogY ^ 2)) = q11EdgeS002G016082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P02LogY ^ 2) 4 q11EdgeS002G016082P02LogP4 q11EdgeS002G016082P02LogP5 q11EdgeS002G016082P02LogP4_exact hBridge19
theorem q11EdgeS002G016082P02LogP6_exact : (q11EdgeS002G016082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G016082P02LogP6 := by
  have hBridge1 : q11EdgeS002G016082P02LogP6 = N3.frac (2320015871212901389279427391998019969347906054800724630287973964531259882182730854118247795704652295884456912716564120699005308102161) (7016785197263433008122776913777562881757342481462999272020411862448755570584915180618268292539540394484875504437197617486794164857480992486906258961) := rfl
  have hBridge2 : q11EdgeS002G016082P02LogP5 = N3.frac (201639585768559932649680840418451570518513164467510689327533326706400200369086994006881402796920784840730987801) (1603670541375581027928449316708654096797440296048185321975383820287031894649459019212848895648338717823022201788983373319449) := rfl
  have hBridge3 : q11EdgeS002G016082P02LogY = N3.frac (-107264887019) (2091758368533) := rfl
  have hInt4 : (2091758368533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2091758368533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4375453072327837844572089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-107264887019 : Int) * (-107264887019 : Int) * (4375453072327837844572089 : Int) = (11505755987198834706361 : Int) * 2091758368533 * 2091758368533 := rfl
  have hBridge8 : (q11EdgeS002G016082P02LogY * q11EdgeS002G016082P02LogY) = N3.frac (11505755987198834706361) (4375453072327837844572089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P02LogY ^ 2) = (q11EdgeS002G016082P02LogY * q11EdgeS002G016082P02LogY) := pow_two q11EdgeS002G016082P02LogY
  have hBridge10 : (q11EdgeS002G016082P02LogY ^ 2) = N3.frac (11505755987198834706361) (4375453072327837844572089) := hBridge9.trans hBridge8
  have hInt11 : (1603670541375581027928449316708654096797440296048185321975383820287031894649459019212848895648338717823022201788983373319449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4375453072327837844572089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7016785197263433008122776913777562881757342481462999272020411862448755570584915180618268292539540394484875504437197617486794164857480992486906258961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (201639585768559932649680840418451570518513164467510689327533326706400200369086994006881402796920784840730987801 : Int) * (11505755987198834706361 : Int) * (7016785197263433008122776913777562881757342481462999272020411862448755570584915180618268292539540394484875504437197617486794164857480992486906258961 : Int) = (2320015871212901389279427391998019969347906054800724630287973964531259882182730854118247795704652295884456912716564120699005308102161 : Int) * 1603670541375581027928449316708654096797440296048185321975383820287031894649459019212848895648338717823022201788983373319449 * 4375453072327837844572089 := rfl
  have hBridge15 : (q11EdgeS002G016082P02LogP5 * (q11EdgeS002G016082P02LogY ^ 2)) = N3.frac (2320015871212901389279427391998019969347906054800724630287973964531259882182730854118247795704652295884456912716564120699005308102161) (7016785197263433008122776913777562881757342481462999272020411862448755570584915180618268292539540394484875504437197617486794164857480992486906258961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7016785197263433008122776913777562881757342481462999272020411862448755570584915180618268292539540394484875504437197617486794164857480992486906258961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7016785197263433008122776913777562881757342481462999272020411862448755570584915180618268292539540394484875504437197617486794164857480992486906258961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2320015871212901389279427391998019969347906054800724630287973964531259882182730854118247795704652295884456912716564120699005308102161 : Int) * 7016785197263433008122776913777562881757342481462999272020411862448755570584915180618268292539540394484875504437197617486794164857480992486906258961 = (2320015871212901389279427391998019969347906054800724630287973964531259882182730854118247795704652295884456912716564120699005308102161 : Int) * 7016785197263433008122776913777562881757342481462999272020411862448755570584915180618268292539540394484875504437197617486794164857480992486906258961 := rfl
  have hBridge19 : (q11EdgeS002G016082P02LogP5 * (q11EdgeS002G016082P02LogY ^ 2)) = q11EdgeS002G016082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P02LogY ^ 2) 5 q11EdgeS002G016082P02LogP5 q11EdgeS002G016082P02LogP6 q11EdgeS002G016082P02LogP5_exact hBridge19
def q11EdgeS002G016082P02LogPositive : QI := ⟨((88211397777 : Rat) / 68719476736), ((705691182217 : Rat) / 549755813888)⟩
theorem q11EdgeS002G016082P02LogPositive_exact : logPos q11EdgeS002G016082P02LogArgument q11EdgeS002G016082P02LogK = q11EdgeS002G016082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G016082P02LogArgument q11EdgeS002G016082P02LogK q11EdgeS002G016082P02LogDown q11EdgeS002G016082P02LogUp q11EdgeS002G016082P02LogY q11EdgeS002G016082P02LogH0 q11EdgeS002G016082P02LogP6 q11EdgeS002G016082P02LogPositive
    q11EdgeS002G016082P02LogDown_exact q11EdgeS002G016082P02LogUp_exact q11EdgeS002G016082P02LogY_exact q11EdgeS002G016082P02LogH0_exact q11EdgeS002G016082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082P02LogDown = N3.frac (992246740757) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G016082P02LogUp = N3.frac (496123370379) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G016082P02LogY = N3.frac (-107264887019) (2091758368533) := rfl
  have hBridge7 : q11EdgeS002G016082P02LogH0 = N3.frac (205985066718432044837159165590414910655543019597781787358224372262230585440960824094825229222571550224833203538217089370068836) (205804386143199565250817662310943942422338171326183782986840923603502426480013907465648941608203468787287849229586199575995955) := rfl
  have hBridge8 : q11EdgeS002G016082P02LogP6 = N3.frac (2320015871212901389279427391998019969347906054800724630287973964531259882182730854118247795704652295884456912716564120699005308102161) (7016785197263433008122776913777562881757342481462999272020411862448755570584915180618268292539540394484875504437197617486794164857480992486906258961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (992246740757 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 992246740756 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G016082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2091758368533 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2091758368532 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-107264887019 : Int) * 1 < (0 : Int) * 2091758368533 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107264887018 rfl
  have hBridge16 : q11EdgeS002G016082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G016082P02LogY) = N3.frac (107264887019) (2091758368533) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-107264887019) (2091758368533))
  have hInt18 : (2091758368533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (205804386143199565250817662310943942422338171326183782986840923603502426480013907465648941608203468787287849229586199575995955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (430493046995834674721685232259801023552569181308468830885476492164461126978540669011496258838493869159608619514333709779777035179407284015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-107264887019 : Int) * (205985066718432044837159165590414910655543019597781787358224372262230585440960824094825229222571550224833203538217089370068836 : Int) * (430493046995834674721685232259801023552569181308468830885476492164461126978540669011496258838493869159608619514333709779777035179407284015 : Int) = (-22094964909153790374287020149976167820799801223250166243995819771160361188250889091336561155109914539510417625646687139975459573792839884 : Int) * 2091758368533 * 205804386143199565250817662310943942422338171326183782986840923603502426480013907465648941608203468787287849229586199575995955 := rfl
  have hBridge22 : (q11EdgeS002G016082P02LogY * q11EdgeS002G016082P02LogH0) = N3.frac (-22094964909153790374287020149976167820799801223250166243995819771160361188250889091336561155109914539510417625646687139975459573792839884) (430493046995834674721685232259801023552569181308468830885476492164461126978540669011496258838493869159608619514333709779777035179407284015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (430493046995834674721685232259801023552569181308468830885476492164461126978540669011496258838493869159608619514333709779777035179407284015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (430493046995834674721685232259801023552569181308468830885476492164461126978540669011496258838493869159608619514333709779777035179407284015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-22094964909153790374287020149976167820799801223250166243995819771160361188250889091336561155109914539510417625646687139975459573792839884 : Int) * (430493046995834674721685232259801023552569181308468830885476492164461126978540669011496258838493869159608619514333709779777035179407284015 : Int) = (-44189929818307580748574040299952335641599602446500332487991639542320722376501778182673122310219829079020835251293374279950919147585679768 : Int) * 1 * 430493046995834674721685232259801023552569181308468830885476492164461126978540669011496258838493869159608619514333709779777035179407284015 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G016082P02LogY * q11EdgeS002G016082P02LogH0)) = N3.frac (-44189929818307580748574040299952335641599602446500332487991639542320722376501778182673122310219829079020835251293374279950919147585679768) (430493046995834674721685232259801023552569181308468830885476492164461126978540669011496258838493869159608619514333709779777035179407284015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2091758368533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7016785197263433008122776913777562881757342481462999272020411862448755570584915180618268292539540394484875504437197617486794164857480992486906258961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14677419156574263205289640374120871743605556697018777152246383392070528958642797702750253905858192590961334416105167890712691153954668683304468666608767771674213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (107264887019 : Int) * (2320015871212901389279427391998019969347906054800724630287973964531259882182730854118247795704652295884456912716564120699005308102161 : Int) * (14677419156574263205289640374120871743605556697018777152246383392070528958642797702750253905858192590961334416105167890712691153954668683304468666608767771674213 : Int) = (248856240307938722016245917023681436683808986072425750027170072739859104556057876179879220672505322010725229420715794776647883679259584974748059 : Int) * 2091758368533 * 7016785197263433008122776913777562881757342481462999272020411862448755570584915180618268292539540394484875504437197617486794164857480992486906258961 := rfl
  have hBridge32 : ((-q11EdgeS002G016082P02LogY) * q11EdgeS002G016082P02LogP6) = N3.frac (248856240307938722016245917023681436683808986072425750027170072739859104556057876179879220672505322010725229420715794776647883679259584974748059) (14677419156574263205289640374120871743605556697018777152246383392070528958642797702750253905858192590961334416105167890712691153954668683304468666608767771674213) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2091758368533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2091758368533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4375453072327837844572089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-107264887019 : Int) * (-107264887019 : Int) * (4375453072327837844572089 : Int) = (11505755987198834706361 : Int) * 2091758368533 * 2091758368533 := rfl
  have hBridge37 : (q11EdgeS002G016082P02LogY * q11EdgeS002G016082P02LogY) = N3.frac (11505755987198834706361) (4375453072327837844572089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G016082P02LogY ^ 2) = (q11EdgeS002G016082P02LogY * q11EdgeS002G016082P02LogY) := pow_two q11EdgeS002G016082P02LogY
  have hBridge39 : (q11EdgeS002G016082P02LogY ^ 2) = N3.frac (11505755987198834706361) (4375453072327837844572089) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4375453072327837844572089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4375453072327837844572089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4375453072327837844572089 - (11505755987198834706361 : Int) * 1) * (4375453072327837844572089 : Int) = (4363947316340639009865728 : Int) * 1 * 4375453072327837844572089 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G016082P02LogY ^ 2)) = N3.frac (4363947316340639009865728) (4375453072327837844572089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (14677419156574263205289640374120871743605556697018777152246383392070528958642797702750253905858192590961334416105167890712691153954668683304468666608767771674213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4375453072327837844572089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (14638823198499563510759787675051720475563550345163811182768647787674523956931359777021646744395618825881552362765284516837490578435277508723172997034148443979776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4363947316340639009865728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (248856240307938722016245917023681436683808986072425750027170072739859104556057876179879220672505322010725229420715794776647883679259584974748059 : Int) * 4375453072327837844572089 * (14638823198499563510759787675051720475563550345163811182768647787674523956931359777021646744395618825881552362765284516837490578435277508723172997034148443979776 : Int) = (248856240307938722016245917023681436683808986072425750027170072739859104556057876179879220672505322010725229420715794776647883679259584974748059 : Int) * 14677419156574263205289640374120871743605556697018777152246383392070528958642797702750253905858192590961334416105167890712691153954668683304468666608767771674213 * (4363947316340639009865728 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G016082P02LogY) * q11EdgeS002G016082P02LogP6) / ((1 : Rat) - (q11EdgeS002G016082P02LogY ^ 2))) = N3.frac (248856240307938722016245917023681436683808986072425750027170072739859104556057876179879220672505322010725229420715794776647883679259584974748059) (14638823198499563510759787675051720475563550345163811182768647787674523956931359777021646744395618825881552362765284516837490578435277508723172997034148443979776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (14638823198499563510759787675051720475563550345163811182768647787674523956931359777021646744395618825881552362765284516837490578435277508723172997034148443979776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7319411599249781755379893837525860237781775172581905591384323893837261978465679888510823372197809412940776181382642258418745289217638754361586498517074221989888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (248856240307938722016245917023681436683808986072425750027170072739859104556057876179879220672505322010725229420715794776647883679259584974748059 : Int) * (7319411599249781755379893837525860237781775172581905591384323893837261978465679888510823372197809412940776181382642258418745289217638754361586498517074221989888 : Int) = (248856240307938722016245917023681436683808986072425750027170072739859104556057876179879220672505322010725229420715794776647883679259584974748059 : Int) * 1 * 14638823198499563510759787675051720475563550345163811182768647787674523956931359777021646744395618825881552362765284516837490578435277508723172997034148443979776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G016082P02LogY) * q11EdgeS002G016082P02LogP6) / ((1 : Rat) - (q11EdgeS002G016082P02LogY ^ 2)))) = N3.frac (248856240307938722016245917023681436683808986072425750027170072739859104556057876179879220672505322010725229420715794776647883679259584974748059) (7319411599249781755379893837525860237781775172581905591384323893837261978465679888510823372197809412940776181382642258418745289217638754361586498517074221989888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G016082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G016082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G016082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G016082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((496123370379 : Int) * 1099511627776 - (992246740757 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G016082P02LogUp - q11EdgeS002G016082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (992246740757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (992246740757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (992246740757 : Int) = (1 : Int) * 1099511627776 * (992246740757 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G016082P02LogUp - q11EdgeS002G016082P02LogDown) / q11EdgeS002G016082P02LogDown) = N3.frac (1) (992246740757) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (430493046995834674721685232259801023552569181308468830885476492164461126978540669011496258838493869159608619514333709779777035179407284015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7319411599249781755379893837525860237781775172581905591384323893837261978465679888510823372197809412940776181382642258418745289217638754361586498517074221989888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2817973465711165975821259127447456191545983441444033652682964699127345861709286757076666998296156623982198829832317269491216936348790920429210801929073575466106880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-44189929818307580748574040299952335641599602446500332487991639542320722376501778182673122310219829079020835251293374279950919147585679768 : Int) * 7319411599249781755379893837525860237781775172581905591384323893837261978465679888510823372197809412940776181382642258418745289217638754361586498517074221989888 - (248856240307938722016245917023681436683808986072425750027170072739859104556057876179879220672505322010725229420715794776647883679259584974748059 : Int) * 430493046995834674721685232259801023552569181308468830885476492164461126978540669011496258838493869159608619514333709779777035179407284015) * (2817973465711165975821259127447456191545983441444033652682964699127345861709286757076666998296156623982198829832317269491216936348790920429210801929073575466106880 : Int) = (-289263788459826918723958405435475508107117638363441867671328598406164462206870175222295736221489230138385012740502381754489282279470711658392960592786103207289371 : Int) * 430493046995834674721685232259801023552569181308468830885476492164461126978540669011496258838493869159608619514333709779777035179407284015 * 7319411599249781755379893837525860237781775172581905591384323893837261978465679888510823372197809412940776181382642258418745289217638754361586498517074221989888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G016082P02LogY * q11EdgeS002G016082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G016082P02LogY) * q11EdgeS002G016082P02LogP6) / ((1 : Rat) - (q11EdgeS002G016082P02LogY ^ 2))))) = N3.frac (-289263788459826918723958405435475508107117638363441867671328598406164462206870175222295736221489230138385012740502381754489282279470711658392960592786103207289371) (2817973465711165975821259127447456191545983441444033652682964699127345861709286757076666998296156623982198829832317269491216936348790920429210801929073575466106880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G016082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2817973465711165975821259127447456191545983441444033652682964699127345861709286757076666998296156623982198829832317269491216936348790920429210801929073575466106880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (268742891856304738599897301430459612993810981888202061909004659569487177058151889522234630422225630186290629370910384129640287051085559885903434937388761088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-289263788459826918723958405435475508107117638363441867671328598406164462206870175222295736221489230138385012740502381754489282279470711658392960592786103207289371 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2817973465711165975821259127447456191545983441444033652682964699127345861709286757076666998296156623982198829832317269491216936348790920429210801929073575466106880) * (268742891856304738599897301430459612993810981888202061909004659569487177058151889522234630422225630186290629370910384129640287051085559885903434937388761088000000000000000000000 : Int) = (344970410999397078605081447182618100375209949143729064569391258426038626572184943444952005624957269751434901303277176629326751089103814823839169094058518633746774225831244834517 : Int) * 2817973465711165975821259127447456191545983441444033652682964699127345861709286757076666998296156623982198829832317269491216936348790920429210801929073575466106880 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G016082P02LogY * q11EdgeS002G016082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G016082P02LogY) * q11EdgeS002G016082P02LogP6) / ((1 : Rat) - (q11EdgeS002G016082P02LogY ^ 2))))) + ((q11EdgeS002G016082P02LogK : Rat) * L2.lo)) = N3.frac (344970410999397078605081447182618100375209949143729064569391258426038626572184943444952005624957269751434901303277176629326751089103814823839169094058518633746774225831244834517) (268742891856304738599897301430459612993810981888202061909004659569487177058151889522234630422225630186290629370910384129640287051085559885903434937388761088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (430493046995834674721685232259801023552569181308468830885476492164461126978540669011496258838493869159608619514333709779777035179407284015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7319411599249781755379893837525860237781775172581905591384323893837261978465679888510823372197809412940776181382642258418745289217638754361586498517074221989888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2817973465711165975821259127447456191545983441444033652682964699127345861709286757076666998296156623982198829832317269491216936348790920429210801929073575466106880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-44189929818307580748574040299952335641599602446500332487991639542320722376501778182673122310219829079020835251293374279950919147585679768 : Int) * 7319411599249781755379893837525860237781775172581905591384323893837261978465679888510823372197809412940776181382642258418745289217638754361586498517074221989888 + (248856240307938722016245917023681436683808986072425750027170072739859104556057876179879220672505322010725229420715794776647883679259584974748059 : Int) * 430493046995834674721685232259801023552569181308468830885476492164461126978540669011496258838493869159608619514333709779777035179407284015) * (2817973465711165975821259127447456191545983441444033652682964699127345861709286757076666998296156623982198829832317269491216936348790920429210801929073575466106880 : Int) = (-289263788459826727104653368322659555597761530128735621138409322638336941285914165530785228056924571631385094911404433496062628328308733639522527562905672651283941 : Int) * 430493046995834674721685232259801023552569181308468830885476492164461126978540669011496258838493869159608619514333709779777035179407284015 * 7319411599249781755379893837525860237781775172581905591384323893837261978465679888510823372197809412940776181382642258418745289217638754361586498517074221989888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G016082P02LogY * q11EdgeS002G016082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G016082P02LogY) * q11EdgeS002G016082P02LogP6) / ((1 : Rat) - (q11EdgeS002G016082P02LogY ^ 2))))) = N3.frac (-289263788459826727104653368322659555597761530128735621138409322638336941285914165530785228056924571631385094911404433496062628328308733639522527562905672651283941) (2817973465711165975821259127447456191545983441444033652682964699127345861709286757076666998296156623982198829832317269491216936348790920429210801929073575466106880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2817973465711165975821259127447456191545983441444033652682964699127345861709286757076666998296156623982198829832317269491216936348790920429210801929073575466106880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (992246740757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2817973465711165975821259127447456191545983441444033652682964699127345861709286757076666998296156623982198829832317269491216936348790920429210801929073575466106880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-289263788459826727104653368322659555597761530128735621138409322638336941285914165530785228056924571631385094911404433496062628328308733639522527562905672651283941 : Int) * 992246740757 + (1 : Int) * 2817973465711165975821259127447456191545983441444033652682964699127345861709286757076666998296156623982198829832317269491216936348790920429210801929073575466106880) * (2817973465711165975821259127447456191545983441444033652682964699127345861709286757076666998296156623982198829832317269491216936348790920429210801929073575466106880 : Int) = (-289263788456986734439561526823289413940834283426718683609325365211410641757891390551452923979289493876908015184397167665702916553484545128903807648652449882480101 : Int) * 2817973465711165975821259127447456191545983441444033652682964699127345861709286757076666998296156623982198829832317269491216936348790920429210801929073575466106880 * 992246740757 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G016082P02LogY * q11EdgeS002G016082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G016082P02LogY) * q11EdgeS002G016082P02LogP6) / ((1 : Rat) - (q11EdgeS002G016082P02LogY ^ 2))))) + ((q11EdgeS002G016082P02LogUp - q11EdgeS002G016082P02LogDown) / q11EdgeS002G016082P02LogDown)) = N3.frac (-289263788456986734439561526823289413940834283426718683609325365211410641757891390551452923979289493876908015184397167665702916553484545128903807648652449882480101) (2817973465711165975821259127447456191545983441444033652682964699127345861709286757076666998296156623982198829832317269491216936348790920429210801929073575466106880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G016082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2817973465711165975821259127447456191545983441444033652682964699127345861709286757076666998296156623982198829832317269491216936348790920429210801929073575466106880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (268742891856304738599897301430459612993810981888202061909004659569487177058151889522234630422225630186290629370910384129640287051085559885903434937388761088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-289263788456986734439561526823289413940834283426718683609325365211410641757891390551452923979289493876908015184397167665702916553484545128903807648652449882480101 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 2817973465711165975821259127447456191545983441444033652682964699127345861709286757076666998296156623982198829832317269491216936348790920429210801929073575466106880) * (268742891856304738599897301430459612993810981888202061909004659569487177058151889522234630422225630186290629370910384129640287051085559885903434937388761088000000000000000000000 : Int) = (344970410999667939686207929721185493307903990700241715673850563243013446495046492256778473517186188759273182129149362082431796730588151778763903859762791396585871401797330950443 : Int) * 2817973465711165975821259127447456191545983441444033652682964699127345861709286757076666998296156623982198829832317269491216936348790920429210801929073575466106880 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G016082P02LogY * q11EdgeS002G016082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G016082P02LogY) * q11EdgeS002G016082P02LogP6) / ((1 : Rat) - (q11EdgeS002G016082P02LogY ^ 2))))) + ((q11EdgeS002G016082P02LogUp - q11EdgeS002G016082P02LogDown) / q11EdgeS002G016082P02LogDown)) + ((q11EdgeS002G016082P02LogK : Rat) * L2.hi)) = N3.frac (344970410999667939686207929721185493307903990700241715673850563243013446495046492256778473517186188759273182129149362082431796730588151778763903859762791396585871401797330950443) (268742891856304738599897301430459612993810981888202061909004659569487177058151889522234630422225630186290629370910384129640287051085559885903434937388761088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (268742891856304738599897301430459612993810981888202061909004659569487177058151889522234630422225630186290629370910384129640287051085559885903434937388761088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1411382364432 : Int) * 268742891856304738599897301430459612993810981888202061909004659569487177058151889522234630422225630186290629370910384129640287051085559885903434937388761088000000000000000000000 ≤ (344970410999397078605081447182618100375209949143729064569391258426038626572184943444952005624957269751434901303277176629326751089103814823839169094058518633746774225831244834517 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58157300203374931519892265219433740913567144904551002550758847795034537997721233300187418726814130623309645747444317157785969911761351873367568825546472816874234680178420744192 rfl
  have hInt115 : (344970410999397078605081447182618100375209949143729064569391258426038626572184943444952005624957269751434901303277176629326751089103814823839169094058518633746774225831244834517 : Int) * 1099511627776 < ((1411382364432 : Int)+1) * 268742891856304738599897301430459612993810981888202061909004659569487177058151889522234630422225630186290629370910384129640287051085559885903434937388761088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 210585591652929807080005036211025872080243836983651059358245811774452639060430656222047211695411499562980983623466066971854317139324208012535866111842288271125765319821579255807 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G016082P02LogY * q11EdgeS002G016082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G016082P02LogY) * q11EdgeS002G016082P02LogP6) / ((1 : Rat) - (q11EdgeS002G016082P02LogY ^ 2))))) + ((q11EdgeS002G016082P02LogK : Rat) * L2.lo))) = N3.frac (1411382364432) 1099511627776 := root129_rdn_cert (1411382364432 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (268742891856304738599897301430459612993810981888202061909004659569487177058151889522234630422225630186290629370910384129640287051085559885903434937388761088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1411382364434 : Int)-1) * 268742891856304738599897301430459612993810981888202061909004659569487177058151889522234630422225630186290629370910384129640287051085559885903434937388761088000000000000000000000 < (344970410999667939686207929721185493307903990700241715673850563243013446495046492256778473517186188759273182129149362082431796730588151778763903859762791396585871401797330950443 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87229316557616200641469866291998168697169872817563392303096197615523650911367775603171267433723554257155258842610779815363120978042053792027058395674250849590285373768118304767 rfl
  have hInt119 : (344970410999667939686207929721185493307903990700241715673850563243013446495046492256778473517186188759273182129149362082431796730588151778763903859762791396585871401797330950443 : Int) * 1099511627776 ≤ (1411382364434 : Int) * 268742891856304738599897301430459612993810981888202061909004659569487177058151889522234630422225630186290629370910384129640287051085559885903434937388761088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 181513575298688537958427435138461444296641109070638669605908461953963526146784113919063362988502075929135370528299604314277166073043506093876376541714510238409714626231881695232 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G016082P02LogY * q11EdgeS002G016082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G016082P02LogY) * q11EdgeS002G016082P02LogP6) / ((1 : Rat) - (q11EdgeS002G016082P02LogY ^ 2))))) + ((q11EdgeS002G016082P02LogUp - q11EdgeS002G016082P02LogDown) / q11EdgeS002G016082P02LogDown)) + ((q11EdgeS002G016082P02LogK : Rat) * L2.hi))) = N3.frac (1411382364434) 1099511627776 := root129_rup_cert (1411382364434 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G016082P02LogPositive.lo = N3.frac (88211397777) (68719476736) := rfl
  have hBridge122 : q11EdgeS002G016082P02LogPositive.hi = N3.frac (705691182217) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1411382364432 : Int) * 68719476736 = (88211397777 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G016082P02LogY * q11EdgeS002G016082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G016082P02LogY) * q11EdgeS002G016082P02LogP6) / ((1 : Rat) - (q11EdgeS002G016082P02LogY ^ 2))))) + ((q11EdgeS002G016082P02LogK : Rat) * L2.lo))) = q11EdgeS002G016082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1411382364434 : Int) * 549755813888 = (705691182217 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G016082P02LogY * q11EdgeS002G016082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G016082P02LogY) * q11EdgeS002G016082P02LogP6) / ((1 : Rat) - (q11EdgeS002G016082P02LogY ^ 2))))) + ((q11EdgeS002G016082P02LogUp - q11EdgeS002G016082P02LogDown) / q11EdgeS002G016082P02LogDown)) + ((q11EdgeS002G016082P02LogK : Rat) * L2.hi))) = q11EdgeS002G016082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G016082P02LogValue : QI := ⟨((88211397777 : Rat) / 68719476736), ((705691182217 : Rat) / 549755813888)⟩
theorem q11EdgeS002G016082P02LogValue_exact : logI q11EdgeS002G016082P02LogArgument = q11EdgeS002G016082P02LogValue := by
  refine q11LogI082_exact q11EdgeS002G016082P02LogArgument q11EdgeS002G016082P02LogK q11EdgeS002G016082P02LogPositive q11EdgeS002G016082P02LogValue q11EdgeS002G016082P02LogK_exact q11EdgeS002G016082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082P02LogArgument = N3.frac (22275246772374440415855508750268910239081) (6170817154591059718602667603752025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6170817154591059718602667603752025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6170817154591059718602667603752024999999 rfl
  have hInt7 : (0 : Int) * 6170817154591059718602667603752025000000 < (22275246772374440415855508750268910239081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22275246772374440415855508750268910239080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G016082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G016082P02LogPositive.lo = N3.frac (88211397777) (68719476736) := rfl
  have hBridge10 : q11EdgeS002G016082P02LogPositive.hi = N3.frac (705691182217) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G016082P02LogValue.lo = N3.frac (88211397777) (68719476736) := rfl
  have hBridge12 : q11EdgeS002G016082P02LogValue.hi = N3.frac (705691182217) (549755813888) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (88211397777 : Int) * 68719476736 = (88211397777 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS002G016082P02LogPositive.lo = q11EdgeS002G016082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (705691182217 : Int) * 549755813888 = (705691182217 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G016082P02LogPositive.hi = q11EdgeS002G016082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G016082P02AtanMagnitude : Rat := ((148658207298149045741 : Rat) / 13265902731250000000)
def q11EdgeS002G016082P02AtanReduced : Rat := ((13265902731250000000 : Rat) / 148658207298149045741)
def q11EdgeS002G016082P02AtanRatio : Rat := ((13265902731250000000 : Rat) / 148658207298149045741)
def q11EdgeS002G016082P02AtanDown : Rat := ((98117786909 : Rat) / 1099511627776)
def q11EdgeS002G016082P02AtanUp : Rat := ((49058893455 : Rat) / 549755813888)
def q11EdgeS002G016082P02AtanIndex : Nat := 0
theorem q11EdgeS002G016082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G016082P02AtanArgument = q11EdgeS002G016082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G016082P02AtanArgument = N3.frac (148658207298149045741) (13265902731250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13265902731250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13265902731249999999 rfl
  have hInt5 : (0 : Int) * 13265902731250000000 ≤ (148658207298149045741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148658207298149045741 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G016082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G016082P02AtanMagnitude = N3.frac (148658207298149045741) (13265902731250000000) := rfl
  have hInt8 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (148658207298149045741 : Int) * 13265902731250000000 = (148658207298149045741 : Int) * 13265902731250000000 := rfl
  have hBridge11 : q11EdgeS002G016082P02AtanArgument = q11EdgeS002G016082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G016082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G016082P02AtanMagnitude = q11EdgeS002G016082P02AtanReduced := by
  have hBridge1 : q11EdgeS002G016082P02AtanMagnitude = N3.frac (148658207298149045741) (13265902731250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13265902731250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13265902731249999999 rfl
  have hInt5 : (1 : Int) * 13265902731250000000 < (148658207298149045741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 135392304566899045740 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G016082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (148658207298149045741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (148658207298149045741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 13265902731250000000 * (148658207298149045741 : Int) = (13265902731250000000 : Int) * 1 * (148658207298149045741 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G016082P02AtanMagnitude) = N3.frac (13265902731250000000) (148658207298149045741) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G016082P02AtanReduced = N3.frac (13265902731250000000) (148658207298149045741) := rfl
  have hInt14 : (148658207298149045741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (148658207298149045741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (13265902731250000000 : Int) * 148658207298149045741 = (13265902731250000000 : Int) * 148658207298149045741 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G016082P02AtanMagnitude) = q11EdgeS002G016082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G016082P02AtanIndex_exact : atIdx q11EdgeS002G016082P02AtanReduced = q11EdgeS002G016082P02AtanIndex := by
  have hBridge1 : q11EdgeS002G016082P02AtanReduced = N3.frac (13265902731250000000) (148658207298149045741) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (148658207298149045741 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148658207298149045740 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (13265902731250000000 : Int) * 8 < (1 : Int) * 148658207298149045741 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42530985448149045740 rfl
  have hBridge13 : q11EdgeS002G016082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G016082P02AtanIndex]
theorem q11EdgeS002G016082P02AtanRatio_exact : (q11EdgeS002G016082P02AtanReduced - (q11EdgeS002G016082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G016082P02AtanReduced * ((q11EdgeS002G016082P02AtanIndex : Rat) / 4)) = q11EdgeS002G016082P02AtanRatio := by
  have hBridge1 : q11EdgeS002G016082P02AtanReduced = N3.frac (13265902731250000000) (148658207298149045741) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G016082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G016082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G016082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G016082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (148658207298149045741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (148658207298149045741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((13265902731250000000 : Int) * 1 - (0 : Int) * 148658207298149045741) * (148658207298149045741 : Int) = (13265902731250000000 : Int) * 148658207298149045741 * 1 := rfl
  have hBridge16 : (q11EdgeS002G016082P02AtanReduced - ((q11EdgeS002G016082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (13265902731250000000) (148658207298149045741) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (148658207298149045741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13265902731250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 148658207298149045741 * 1 := rfl
  have hBridge22 : (q11EdgeS002G016082P02AtanReduced * ((q11EdgeS002G016082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G016082P02AtanReduced * ((q11EdgeS002G016082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (148658207298149045741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (148658207298149045741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (13265902731250000000 : Int) * 1 * (148658207298149045741 : Int) = (13265902731250000000 : Int) * 148658207298149045741 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G016082P02AtanReduced - ((q11EdgeS002G016082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G016082P02AtanReduced * ((q11EdgeS002G016082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (13265902731250000000) (148658207298149045741) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G016082P02AtanRatio = N3.frac (13265902731250000000) (148658207298149045741) := rfl
  have hInt35 : (148658207298149045741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (148658207298149045741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (13265902731250000000 : Int) * 148658207298149045741 = (13265902731250000000 : Int) * 148658207298149045741 := rfl
  have hBridge38 : ((q11EdgeS002G016082P02AtanReduced - ((q11EdgeS002G016082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G016082P02AtanReduced * ((q11EdgeS002G016082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G016082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G016082P02AtanDown_exact : rdn q11EdgeS002G016082P02AtanRatio = q11EdgeS002G016082P02AtanDown := by
  have hBridge1 : q11EdgeS002G016082P02AtanRatio = N3.frac (13265902731250000000) (148658207298149045741) := rfl
  have hInt2 : 0 < (148658207298149045741 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (98117786909 : Int) * 148658207298149045741 ≤ (13265902731250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1035063062867995431 rfl
  have hInt4 : (13265902731250000000 : Int) * 1099511627776 < ((98117786909 : Int)+1) * 148658207298149045741 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 147623144235281050309 rfl
  have hBridge5 : (rdn q11EdgeS002G016082P02AtanRatio) = N3.frac (98117786909) 1099511627776 := root129_rdn_cert (98117786909 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G016082P02AtanDown = N3.frac (98117786909) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (98117786909 : Int) * 1099511627776 = (98117786909 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G016082P02AtanRatio) = q11EdgeS002G016082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G016082P02AtanUp_exact : rup q11EdgeS002G016082P02AtanRatio = q11EdgeS002G016082P02AtanUp := by
  have hBridge1 : q11EdgeS002G016082P02AtanRatio = N3.frac (13265902731250000000) (148658207298149045741) := rfl
  have hInt2 : 0 < (148658207298149045741 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((98117786910 : Int)-1) * 148658207298149045741 < (13265902731250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1035063062867995430 rfl
  have hInt4 : (13265902731250000000 : Int) * 1099511627776 ≤ (98117786910 : Int) * 148658207298149045741 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 147623144235281050310 rfl
  have hBridge5 : (rup q11EdgeS002G016082P02AtanRatio) = N3.frac (98117786910) 1099511627776 := root129_rup_cert (98117786910 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G016082P02AtanUp = N3.frac (49058893455) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (98117786910 : Int) * 549755813888 = (49058893455 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G016082P02AtanRatio) = q11EdgeS002G016082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G016082P02AtanH0 : Rat := ((8923857985072238377674310644796913034424649401491790401975153369872690751558195710116164423405447330967874322563116662937933 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G016082P02AtanH1 : Rat := ((2455344001196552273470436456693374570388246589628454995233368735585276326614534546611061939256862747 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G016082P02AtanH2 : Rat := ((1217503210801384451305184913486195409954822906132987576024201559913433602493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G016082P02AtanH3 : Rat := ((143798340360905229841210814341260607647108798195055 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G016082P02AtanH4 : Rat := ((13211540114789641535799407 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G016082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G016082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G016082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G016082P02AtanP1 : Rat := ((9627100107919931774281 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G016082P02AtanP2 : Rat := ((92681056487911962015072904365465788733066961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G016082P02AtanP3 : Rat := ((892249808916910542459050730875026354795439108173480215527510630041 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G016082P02AtanP4 : Rat := ((8589778231715527987235772064554703147519844623648500069055806591732221654647705309775521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G016082P02AtanP5 : Rat := ((82694654941556840208861372284658710094860235497631035694487066388447435589144438887042419540687766767351175401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G016082P02AtanP6 : Rat := ((796109721512263375765252667843554547237301519083394524240966473777059540757059123830327146281835196248133627162863742436252771661681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G016082P02AtanH6_exact : hsum (-q11EdgeS002G016082P02AtanDown ^ 2) 6 0 = q11EdgeS002G016082P02AtanH6 := by
  have hBridge1 : q11EdgeS002G016082P02AtanDown = N3.frac (98117786909) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (98117786909 : Int) * (98117786909 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9627100107919931774281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G016082P02AtanDown * q11EdgeS002G016082P02AtanDown) = N3.frac (9627100107919931774281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P02AtanDown ^ 2) = (q11EdgeS002G016082P02AtanDown * q11EdgeS002G016082P02AtanDown) := pow_two q11EdgeS002G016082P02AtanDown
  have hBridge8 : (q11EdgeS002G016082P02AtanDown ^ 2) = N3.frac (9627100107919931774281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082P02AtanDown ^ 2)) = N3.frac (-9627100107919931774281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9627100107919931774281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G016082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G016082P02AtanH5_exact : hsum (-q11EdgeS002G016082P02AtanDown ^ 2) 5 1 = q11EdgeS002G016082P02AtanH5 := by
  have hBridge1 : q11EdgeS002G016082P02AtanDown = N3.frac (98117786909) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (98117786909 : Int) * (98117786909 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9627100107919931774281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G016082P02AtanDown * q11EdgeS002G016082P02AtanDown) = N3.frac (9627100107919931774281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P02AtanDown ^ 2) = (q11EdgeS002G016082P02AtanDown * q11EdgeS002G016082P02AtanDown) := pow_two q11EdgeS002G016082P02AtanDown
  have hBridge8 : (q11EdgeS002G016082P02AtanDown ^ 2) = N3.frac (9627100107919931774281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082P02AtanDown ^ 2)) = N3.frac (-9627100107919931774281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9627100107919931774281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9627100107919931774281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G016082P02AtanDown ^ 2)) * q11EdgeS002G016082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G016082P02AtanDown ^ 2)) * q11EdgeS002G016082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G016082P02AtanDown ^ 2)) * q11EdgeS002G016082P02AtanH6)) = q11EdgeS002G016082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082P02AtanDown ^ 2) 5 0 q11EdgeS002G016082P02AtanH6 q11EdgeS002G016082P02AtanH5 q11EdgeS002G016082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_954ffa37825490f0 : q11EdgeS002G016082P02AtanH4 = N3.frac (13211540114789641535799407) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G016082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P02AtanH4_exact : hsum (-q11EdgeS002G016082P02AtanDown ^ 2) 4 2 = q11EdgeS002G016082P02AtanH4 := by
  have hBridge1 : q11EdgeS002G016082P02AtanDown = N3.frac (98117786909) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (98117786909 : Int) * (98117786909 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9627100107919931774281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G016082P02AtanDown * q11EdgeS002G016082P02AtanDown) = N3.frac (9627100107919931774281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P02AtanDown ^ 2) = (q11EdgeS002G016082P02AtanDown * q11EdgeS002G016082P02AtanDown) := pow_two q11EdgeS002G016082P02AtanDown
  have hBridge8 : (q11EdgeS002G016082P02AtanDown ^ 2) = N3.frac (9627100107919931774281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082P02AtanDown ^ 2)) = N3.frac (-9627100107919931774281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9627100107919931774281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082P02AtanH4 = N3.frac (13211540114789641535799407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_954ffa37825490f0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9627100107919931774281 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-9627100107919931774281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G016082P02AtanDown ^ 2)) * q11EdgeS002G016082P02AtanH5) = N3.frac (-9627100107919931774281) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-9627100107919931774281 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13211540114789641535799407 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G016082P02AtanDown ^ 2)) * q11EdgeS002G016082P02AtanH5)) = N3.frac (13211540114789641535799407) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13211540114789641535799407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13211540114789641535799407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G016082P02AtanDown ^ 2)) * q11EdgeS002G016082P02AtanH5)) = q11EdgeS002G016082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082P02AtanDown ^ 2) 4 1 q11EdgeS002G016082P02AtanH5 q11EdgeS002G016082P02AtanH4 q11EdgeS002G016082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ff16e5b867ac7710 : q11EdgeS002G016082P02AtanH3 = N3.frac (143798340360905229841210814341260607647108798195055) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G016082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P02AtanH3_exact : hsum (-q11EdgeS002G016082P02AtanDown ^ 2) 3 3 = q11EdgeS002G016082P02AtanH3 := by
  have hBridge1 : q11EdgeS002G016082P02AtanDown = N3.frac (98117786909) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (98117786909 : Int) * (98117786909 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9627100107919931774281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G016082P02AtanDown * q11EdgeS002G016082P02AtanDown) = N3.frac (9627100107919931774281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P02AtanDown ^ 2) = (q11EdgeS002G016082P02AtanDown * q11EdgeS002G016082P02AtanDown) := pow_two q11EdgeS002G016082P02AtanDown
  have hBridge8 : (q11EdgeS002G016082P02AtanDown ^ 2) = N3.frac (9627100107919931774281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082P02AtanDown ^ 2)) = N3.frac (-9627100107919931774281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9627100107919931774281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082P02AtanH3 = N3.frac (143798340360905229841210814341260607647108798195055) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ff16e5b867ac7710
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082P02AtanH4 = N3.frac (13211540114789641535799407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_954ffa37825490f0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-9627100107919931774281 : Int) * (13211540114789641535799407 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-127188819264879865850569156807344471261217651367 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082P02AtanDown ^ 2)) * q11EdgeS002G016082P02AtanH4) = N3.frac (-127188819264879865850569156807344471261217651367) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-127188819264879865850569156807344471261217651367 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143798340360905229841210814341260607647108798195055 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G016082P02AtanDown ^ 2)) * q11EdgeS002G016082P02AtanH4)) = N3.frac (143798340360905229841210814341260607647108798195055) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143798340360905229841210814341260607647108798195055 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143798340360905229841210814341260607647108798195055 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G016082P02AtanDown ^ 2)) * q11EdgeS002G016082P02AtanH4)) = q11EdgeS002G016082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082P02AtanDown ^ 2) 3 2 q11EdgeS002G016082P02AtanH4 q11EdgeS002G016082P02AtanH3 q11EdgeS002G016082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4bc65f51035b5b01 : q11EdgeS002G016082P02AtanH2 = N3.frac (1217503210801384451305184913486195409954822906132987576024201559913433602493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G016082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P02AtanH2_exact : hsum (-q11EdgeS002G016082P02AtanDown ^ 2) 2 4 = q11EdgeS002G016082P02AtanH2 := by
  have hBridge1 : q11EdgeS002G016082P02AtanDown = N3.frac (98117786909) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (98117786909 : Int) * (98117786909 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9627100107919931774281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G016082P02AtanDown * q11EdgeS002G016082P02AtanDown) = N3.frac (9627100107919931774281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P02AtanDown ^ 2) = (q11EdgeS002G016082P02AtanDown * q11EdgeS002G016082P02AtanDown) := pow_two q11EdgeS002G016082P02AtanDown
  have hBridge8 : (q11EdgeS002G016082P02AtanDown ^ 2) = N3.frac (9627100107919931774281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082P02AtanDown ^ 2)) = N3.frac (-9627100107919931774281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9627100107919931774281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082P02AtanH2 = N3.frac (1217503210801384451305184913486195409954822906132987576024201559913433602493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4bc65f51035b5b01
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082P02AtanH3 = N3.frac (143798340360905229841210814341260607647108798195055) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ff16e5b867ac7710
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-9627100107919931774281 : Int) * (143798340360905229841210814341260607647108798195055 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1384361018007177819208050905729424302724686880363272390814307516470380455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082P02AtanDown ^ 2)) * q11EdgeS002G016082P02AtanH3) = N3.frac (-1384361018007177819208050905729424302724686880363272390814307516470380455) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1384361018007177819208050905729424302724686880363272390814307516470380455 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1217503210801384451305184913486195409954822906132987576024201559913433602493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G016082P02AtanDown ^ 2)) * q11EdgeS002G016082P02AtanH3)) = N3.frac (1217503210801384451305184913486195409954822906132987576024201559913433602493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1217503210801384451305184913486195409954822906132987576024201559913433602493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1217503210801384451305184913486195409954822906132987576024201559913433602493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G016082P02AtanDown ^ 2)) * q11EdgeS002G016082P02AtanH3)) = q11EdgeS002G016082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082P02AtanDown ^ 2) 2 3 q11EdgeS002G016082P02AtanH3 q11EdgeS002G016082P02AtanH2 q11EdgeS002G016082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c01b2a005f4ead80 : q11EdgeS002G016082P02AtanH1 = N3.frac (2455344001196552273470436456693374570388246589628454995233368735585276326614534546611061939256862747) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G016082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P02AtanH1_exact : hsum (-q11EdgeS002G016082P02AtanDown ^ 2) 1 5 = q11EdgeS002G016082P02AtanH1 := by
  have hBridge1 : q11EdgeS002G016082P02AtanDown = N3.frac (98117786909) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (98117786909 : Int) * (98117786909 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9627100107919931774281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G016082P02AtanDown * q11EdgeS002G016082P02AtanDown) = N3.frac (9627100107919931774281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P02AtanDown ^ 2) = (q11EdgeS002G016082P02AtanDown * q11EdgeS002G016082P02AtanDown) := pow_two q11EdgeS002G016082P02AtanDown
  have hBridge8 : (q11EdgeS002G016082P02AtanDown ^ 2) = N3.frac (9627100107919931774281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082P02AtanDown ^ 2)) = N3.frac (-9627100107919931774281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9627100107919931774281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082P02AtanH1 = N3.frac (2455344001196552273470436456693374570388246589628454995233368735585276326614534546611061939256862747) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c01b2a005f4ead80
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082P02AtanH2 = N3.frac (1217503210801384451305184913486195409954822906132987576024201559913433602493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4bc65f51035b5b01
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9627100107919931774281 : Int) * (1217503210801384451305184913486195409954822906132987576024201559913433602493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-11721025292098871695813613932458121977877133693478954055464321449387456662105288665459271154882533 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082P02AtanDown ^ 2)) * q11EdgeS002G016082P02AtanH2) = N3.frac (-11721025292098871695813613932458121977877133693478954055464321449387456662105288665459271154882533) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-11721025292098871695813613932458121977877133693478954055464321449387456662105288665459271154882533 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2455344001196552273470436456693374570388246589628454995233368735585276326614534546611061939256862747 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G016082P02AtanDown ^ 2)) * q11EdgeS002G016082P02AtanH2)) = N3.frac (2455344001196552273470436456693374570388246589628454995233368735585276326614534546611061939256862747) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2455344001196552273470436456693374570388246589628454995233368735585276326614534546611061939256862747 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2455344001196552273470436456693374570388246589628454995233368735585276326614534546611061939256862747 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G016082P02AtanDown ^ 2)) * q11EdgeS002G016082P02AtanH2)) = q11EdgeS002G016082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082P02AtanDown ^ 2) 1 4 q11EdgeS002G016082P02AtanH2 q11EdgeS002G016082P02AtanH1 q11EdgeS002G016082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2207f32cd9486928 : q11EdgeS002G016082P02AtanH0 = N3.frac (8923857985072238377674310644796913034424649401491790401975153369872690751558195710116164423405447330967874322563116662937933) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G016082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P02AtanH0_exact : hsum (-q11EdgeS002G016082P02AtanDown ^ 2) 0 6 = q11EdgeS002G016082P02AtanH0 := by
  have hBridge1 : q11EdgeS002G016082P02AtanDown = N3.frac (98117786909) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (98117786909 : Int) * (98117786909 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9627100107919931774281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G016082P02AtanDown * q11EdgeS002G016082P02AtanDown) = N3.frac (9627100107919931774281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P02AtanDown ^ 2) = (q11EdgeS002G016082P02AtanDown * q11EdgeS002G016082P02AtanDown) := pow_two q11EdgeS002G016082P02AtanDown
  have hBridge8 : (q11EdgeS002G016082P02AtanDown ^ 2) = N3.frac (9627100107919931774281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082P02AtanDown ^ 2)) = N3.frac (-9627100107919931774281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9627100107919931774281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082P02AtanH0 = N3.frac (8923857985072238377674310644796913034424649401491790401975153369872690751558195710116164423405447330967874322563116662937933) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2207f32cd9486928
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082P02AtanH1 = N3.frac (2455344001196552273470436456693374570388246589628454995233368735585276326614534546611061939256862747) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c01b2a005f4ead80
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9627100107919931774281 : Int) * (2455344001196552273470436456693374570388246589628454995233368735585276326614534546611061939256862747 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-23637842498899885483449286193523110127781170661469069983081300540653258730159029275556725710230254957530168322453401609907 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082P02AtanDown ^ 2)) * q11EdgeS002G016082P02AtanH1) = N3.frac (-23637842498899885483449286193523110127781170661469069983081300540653258730159029275556725710230254957530168322453401609907) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-23637842498899885483449286193523110127781170661469069983081300540653258730159029275556725710230254957530168322453401609907 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8923857985072238377674310644796913034424649401491790401975153369872690751558195710116164423405447330967874322563116662937933 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G016082P02AtanDown ^ 2)) * q11EdgeS002G016082P02AtanH1)) = N3.frac (8923857985072238377674310644796913034424649401491790401975153369872690751558195710116164423405447330967874322563116662937933) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8923857985072238377674310644796913034424649401491790401975153369872690751558195710116164423405447330967874322563116662937933 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8923857985072238377674310644796913034424649401491790401975153369872690751558195710116164423405447330967874322563116662937933 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G016082P02AtanDown ^ 2)) * q11EdgeS002G016082P02AtanH1)) = q11EdgeS002G016082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082P02AtanDown ^ 2) 0 5 q11EdgeS002G016082P02AtanH1 q11EdgeS002G016082P02AtanH0 q11EdgeS002G016082P02AtanH1_exact hBridge33
theorem q11EdgeS002G016082P02AtanP0_exact : (q11EdgeS002G016082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G016082P02AtanP0 := by
  have hBridge1 : q11EdgeS002G016082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G016082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3f4845338bd431c4 : q11EdgeS002G016082P02AtanP1 = N3.frac (9627100107919931774281) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G016082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P02AtanP1_exact : (q11EdgeS002G016082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G016082P02AtanP1 := by
  have hBridge1 : q11EdgeS002G016082P02AtanP1 = N3.frac (9627100107919931774281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3f4845338bd431c4
  have hBridge2 : q11EdgeS002G016082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G016082P02AtanDown = N3.frac (98117786909) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (98117786909 : Int) * (98117786909 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9627100107919931774281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G016082P02AtanDown * q11EdgeS002G016082P02AtanDown) = N3.frac (9627100107919931774281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P02AtanDown ^ 2) = (q11EdgeS002G016082P02AtanDown * q11EdgeS002G016082P02AtanDown) := pow_two q11EdgeS002G016082P02AtanDown
  have hBridge10 : (q11EdgeS002G016082P02AtanDown ^ 2) = N3.frac (9627100107919931774281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9627100107919931774281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9627100107919931774281 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P02AtanP0 * (q11EdgeS002G016082P02AtanDown ^ 2)) = N3.frac (9627100107919931774281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9627100107919931774281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9627100107919931774281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082P02AtanP0 * (q11EdgeS002G016082P02AtanDown ^ 2)) = q11EdgeS002G016082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P02AtanDown ^ 2) 0 q11EdgeS002G016082P02AtanP0 q11EdgeS002G016082P02AtanP1 q11EdgeS002G016082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0ce66b32cfe74b17 : q11EdgeS002G016082P02AtanP2 = N3.frac (92681056487911962015072904365465788733066961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G016082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P02AtanP2_exact : (q11EdgeS002G016082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G016082P02AtanP2 := by
  have hBridge1 : q11EdgeS002G016082P02AtanP2 = N3.frac (92681056487911962015072904365465788733066961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0ce66b32cfe74b17
  have hBridge2 : q11EdgeS002G016082P02AtanP1 = N3.frac (9627100107919931774281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3f4845338bd431c4
  have hBridge3 : q11EdgeS002G016082P02AtanDown = N3.frac (98117786909) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (98117786909 : Int) * (98117786909 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9627100107919931774281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G016082P02AtanDown * q11EdgeS002G016082P02AtanDown) = N3.frac (9627100107919931774281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P02AtanDown ^ 2) = (q11EdgeS002G016082P02AtanDown * q11EdgeS002G016082P02AtanDown) := pow_two q11EdgeS002G016082P02AtanDown
  have hBridge10 : (q11EdgeS002G016082P02AtanDown ^ 2) = N3.frac (9627100107919931774281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9627100107919931774281 : Int) * (9627100107919931774281 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (92681056487911962015072904365465788733066961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P02AtanP1 * (q11EdgeS002G016082P02AtanDown ^ 2)) = N3.frac (92681056487911962015072904365465788733066961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (92681056487911962015072904365465788733066961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (92681056487911962015072904365465788733066961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082P02AtanP1 * (q11EdgeS002G016082P02AtanDown ^ 2)) = q11EdgeS002G016082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P02AtanDown ^ 2) 1 q11EdgeS002G016082P02AtanP1 q11EdgeS002G016082P02AtanP2 q11EdgeS002G016082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5ba37b338f044f01 : q11EdgeS002G016082P02AtanP3 = N3.frac (892249808916910542459050730875026354795439108173480215527510630041) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G016082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P02AtanP3_exact : (q11EdgeS002G016082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G016082P02AtanP3 := by
  have hBridge1 : q11EdgeS002G016082P02AtanP3 = N3.frac (892249808916910542459050730875026354795439108173480215527510630041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5ba37b338f044f01
  have hBridge2 : q11EdgeS002G016082P02AtanP2 = N3.frac (92681056487911962015072904365465788733066961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0ce66b32cfe74b17
  have hBridge3 : q11EdgeS002G016082P02AtanDown = N3.frac (98117786909) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (98117786909 : Int) * (98117786909 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9627100107919931774281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G016082P02AtanDown * q11EdgeS002G016082P02AtanDown) = N3.frac (9627100107919931774281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P02AtanDown ^ 2) = (q11EdgeS002G016082P02AtanDown * q11EdgeS002G016082P02AtanDown) := pow_two q11EdgeS002G016082P02AtanDown
  have hBridge10 : (q11EdgeS002G016082P02AtanDown ^ 2) = N3.frac (9627100107919931774281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (92681056487911962015072904365465788733066961 : Int) * (9627100107919931774281 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (892249808916910542459050730875026354795439108173480215527510630041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P02AtanP2 * (q11EdgeS002G016082P02AtanDown ^ 2)) = N3.frac (892249808916910542459050730875026354795439108173480215527510630041) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (892249808916910542459050730875026354795439108173480215527510630041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (892249808916910542459050730875026354795439108173480215527510630041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082P02AtanP2 * (q11EdgeS002G016082P02AtanDown ^ 2)) = q11EdgeS002G016082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P02AtanDown ^ 2) 2 q11EdgeS002G016082P02AtanP2 q11EdgeS002G016082P02AtanP3 q11EdgeS002G016082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d36398e845ce1c21 : q11EdgeS002G016082P02AtanP4 = N3.frac (8589778231715527987235772064554703147519844623648500069055806591732221654647705309775521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G016082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P02AtanP4_exact : (q11EdgeS002G016082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G016082P02AtanP4 := by
  have hBridge1 : q11EdgeS002G016082P02AtanP4 = N3.frac (8589778231715527987235772064554703147519844623648500069055806591732221654647705309775521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d36398e845ce1c21
  have hBridge2 : q11EdgeS002G016082P02AtanP3 = N3.frac (892249808916910542459050730875026354795439108173480215527510630041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5ba37b338f044f01
  have hBridge3 : q11EdgeS002G016082P02AtanDown = N3.frac (98117786909) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (98117786909 : Int) * (98117786909 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9627100107919931774281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G016082P02AtanDown * q11EdgeS002G016082P02AtanDown) = N3.frac (9627100107919931774281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P02AtanDown ^ 2) = (q11EdgeS002G016082P02AtanDown * q11EdgeS002G016082P02AtanDown) := pow_two q11EdgeS002G016082P02AtanDown
  have hBridge10 : (q11EdgeS002G016082P02AtanDown ^ 2) = N3.frac (9627100107919931774281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (892249808916910542459050730875026354795439108173480215527510630041 : Int) * (9627100107919931774281 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (8589778231715527987235772064554703147519844623648500069055806591732221654647705309775521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P02AtanP3 * (q11EdgeS002G016082P02AtanDown ^ 2)) = N3.frac (8589778231715527987235772064554703147519844623648500069055806591732221654647705309775521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8589778231715527987235772064554703147519844623648500069055806591732221654647705309775521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (8589778231715527987235772064554703147519844623648500069055806591732221654647705309775521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082P02AtanP3 * (q11EdgeS002G016082P02AtanDown ^ 2)) = q11EdgeS002G016082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P02AtanDown ^ 2) 3 q11EdgeS002G016082P02AtanP3 q11EdgeS002G016082P02AtanP4 q11EdgeS002G016082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ddea79b1527b08b6 : q11EdgeS002G016082P02AtanP5 = N3.frac (82694654941556840208861372284658710094860235497631035694487066388447435589144438887042419540687766767351175401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G016082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P02AtanP5_exact : (q11EdgeS002G016082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G016082P02AtanP5 := by
  have hBridge1 : q11EdgeS002G016082P02AtanP5 = N3.frac (82694654941556840208861372284658710094860235497631035694487066388447435589144438887042419540687766767351175401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ddea79b1527b08b6
  have hBridge2 : q11EdgeS002G016082P02AtanP4 = N3.frac (8589778231715527987235772064554703147519844623648500069055806591732221654647705309775521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d36398e845ce1c21
  have hBridge3 : q11EdgeS002G016082P02AtanDown = N3.frac (98117786909) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (98117786909 : Int) * (98117786909 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9627100107919931774281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G016082P02AtanDown * q11EdgeS002G016082P02AtanDown) = N3.frac (9627100107919931774281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P02AtanDown ^ 2) = (q11EdgeS002G016082P02AtanDown * q11EdgeS002G016082P02AtanDown) := pow_two q11EdgeS002G016082P02AtanDown
  have hBridge10 : (q11EdgeS002G016082P02AtanDown ^ 2) = N3.frac (9627100107919931774281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8589778231715527987235772064554703147519844623648500069055806591732221654647705309775521 : Int) * (9627100107919931774281 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (82694654941556840208861372284658710094860235497631035694487066388447435589144438887042419540687766767351175401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P02AtanP4 * (q11EdgeS002G016082P02AtanDown ^ 2)) = N3.frac (82694654941556840208861372284658710094860235497631035694487066388447435589144438887042419540687766767351175401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (82694654941556840208861372284658710094860235497631035694487066388447435589144438887042419540687766767351175401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (82694654941556840208861372284658710094860235497631035694487066388447435589144438887042419540687766767351175401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082P02AtanP4 * (q11EdgeS002G016082P02AtanDown ^ 2)) = q11EdgeS002G016082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P02AtanDown ^ 2) 4 q11EdgeS002G016082P02AtanP4 q11EdgeS002G016082P02AtanP5 q11EdgeS002G016082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_656c7fe071e29971 : q11EdgeS002G016082P02AtanP6 = N3.frac (796109721512263375765252667843554547237301519083394524240966473777059540757059123830327146281835196248133627162863742436252771661681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G016082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P02AtanP6_exact : (q11EdgeS002G016082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G016082P02AtanP6 := by
  have hBridge1 : q11EdgeS002G016082P02AtanP6 = N3.frac (796109721512263375765252667843554547237301519083394524240966473777059540757059123830327146281835196248133627162863742436252771661681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_656c7fe071e29971
  have hBridge2 : q11EdgeS002G016082P02AtanP5 = N3.frac (82694654941556840208861372284658710094860235497631035694487066388447435589144438887042419540687766767351175401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ddea79b1527b08b6
  have hBridge3 : q11EdgeS002G016082P02AtanDown = N3.frac (98117786909) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (98117786909 : Int) * (98117786909 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9627100107919931774281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G016082P02AtanDown * q11EdgeS002G016082P02AtanDown) = N3.frac (9627100107919931774281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P02AtanDown ^ 2) = (q11EdgeS002G016082P02AtanDown * q11EdgeS002G016082P02AtanDown) := pow_two q11EdgeS002G016082P02AtanDown
  have hBridge10 : (q11EdgeS002G016082P02AtanDown ^ 2) = N3.frac (9627100107919931774281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (82694654941556840208861372284658710094860235497631035694487066388447435589144438887042419540687766767351175401 : Int) * (9627100107919931774281 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (796109721512263375765252667843554547237301519083394524240966473777059540757059123830327146281835196248133627162863742436252771661681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P02AtanP5 * (q11EdgeS002G016082P02AtanDown ^ 2)) = N3.frac (796109721512263375765252667843554547237301519083394524240966473777059540757059123830327146281835196248133627162863742436252771661681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (796109721512263375765252667843554547237301519083394524240966473777059540757059123830327146281835196248133627162863742436252771661681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (796109721512263375765252667843554547237301519083394524240966473777059540757059123830327146281835196248133627162863742436252771661681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082P02AtanP5 * (q11EdgeS002G016082P02AtanDown ^ 2)) = q11EdgeS002G016082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P02AtanDown ^ 2) 5 q11EdgeS002G016082P02AtanP5 q11EdgeS002G016082P02AtanP6 q11EdgeS002G016082P02AtanP5_exact hBridge19
def q11EdgeS002G016082P02AtanSeries : QI := ⟨((13760791026375175359083453683117973087700971369741281178345078361166621470100596837868516520660574211804779104775562197652672900797670322651712707187085343749451 : Rat) / (45045 * 2 ^ 520)), ((13760791026516335842323837411667113121905569768240118368030403839708516073750176643547893626255504423317151830116136110625662799340101414910253132848584411548341 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G016082P02AtanShifted : QI := ⟨((13760791026375175359083453683117973087700971369741281178345078361166621470100596837868516520660574211804779104775562197652672900797670322651712707187085343749451 : Rat) / (45045 * 2 ^ 520)), ((13760791026516335842323837411667113121905569768240118368030403839708516073750176643547893626255504423317151830116136110625662799340101414910253132848584411548341 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G016082P02AtanPositive : QI := ⟨((4369808336183654869959059106972861621891532891364569089042796870613520545519134532114206738965951278141170207307035674145075651148966579472079073242452564719269703520403811807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4369808336186347292520961072210490526629634806766702851085130087495831080646106994233822467102687170507236653093980291684393176619871964115333273711185725851132982724980937249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G016082P02AtanValue : QI := ⟨((814625125327 : Rat) / 549755813888), ((50914070333 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_7964947b21d47ee0 : q11EdgeS002G016082P02AtanSeries.lo = N3.frac (13760791026375175359083453683117973087700971369741281178345078361166621470100596837868516520660574211804779104775562197652672900797670322651712707187085343749451) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G016082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1ead7cc0d5c4a32e : q11EdgeS002G016082P02AtanSeries.hi = N3.frac (13760791026516335842323837411667113121905569768240118368030403839708516073750176643547893626255504423317151830116136110625662799340101414910253132848584411548341) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G016082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P02AtanSeries_exact : atser q11EdgeS002G016082P02AtanRatio = q11EdgeS002G016082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G016082P02AtanRatio q11EdgeS002G016082P02AtanDown q11EdgeS002G016082P02AtanUp q11EdgeS002G016082P02AtanH0 q11EdgeS002G016082P02AtanP6 q11EdgeS002G016082P02AtanSeries
    q11EdgeS002G016082P02AtanDown_exact q11EdgeS002G016082P02AtanUp_exact q11EdgeS002G016082P02AtanH0_exact q11EdgeS002G016082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082P02AtanDown = N3.frac (98117786909) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G016082P02AtanUp = N3.frac (49058893455) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G016082P02AtanH0 = N3.frac (8923857985072238377674310644796913034424649401491790401975153369872690751558195710116164423405447330967874322563116662937933) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2207f32cd9486928
  have hBridge7 : q11EdgeS002G016082P02AtanP6 = N3.frac (796109721512263375765252667843554547237301519083394524240966473777059540757059123830327146281835196248133627162863742436252771661681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_656c7fe071e29971
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (98117786909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 98117786909 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G016082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (98117786909 : Int) * (8923857985072238377674310644796913034424649401491790401975153369872690751558195710116164423405447330967874322563116662937933 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (875589196185495988112299874849653902692682331392605877373889551057761931619842106397695756532102533329728689505940611437051287986919097 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G016082P02AtanDown * q11EdgeS002G016082P02AtanH0) = N3.frac (875589196185495988112299874849653902692682331392605877373889551057761931619842106397695756532102533329728689505940611437051287986919097) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (98117786909 : Int) * (796109721512263375765252667843554547237301519083394524240966473777059540757059123830327146281835196248133627162863742436252771661681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (78112524011523591133620056070017641614947525105606500929852583442270664392606527649498282810639177442930571518923118918562509966361450198734029 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G016082P02AtanDown * q11EdgeS002G016082P02AtanP6) = N3.frac (78112524011523591133620056070017641614947525105606500929852583442270664392606527649498282810639177442930571518923118918562509966361450198734029) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (78112524011523591133620056070017641614947525105606500929852583442270664392606527649498282810639177442930571518923118918562509966361450198734029 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (78112524011523591133620056070017641614947525105606500929852583442270664392606527649498282810639177442930571518923118918562509966361450198734029 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G016082P02AtanDown * q11EdgeS002G016082P02AtanP6) / (13 : Rat)) = N3.frac (78112524011523591133620056070017641614947525105606500929852583442270664392606527649498282810639177442930571518923118918562509966361450198734029) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((875589196185495988112299874849653902692682331392605877373889551057761931619842106397695756532102533329728689505940611437051287986919097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (78112524011523591133620056070017641614947525105606500929852583442270664392606527649498282810639177442930571518923118918562509966361450198734029 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13760791026375175359083453683117973087700971369741281178345078361166621470100596837868516520660574211804779104775562197652672900797670322651712707187085343749451 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G016082P02AtanDown * q11EdgeS002G016082P02AtanH0) - ((q11EdgeS002G016082P02AtanDown * q11EdgeS002G016082P02AtanP6) / (13 : Rat))) = N3.frac (13760791026375175359083453683117973087700971369741281178345078361166621470100596837868516520660574211804779104775562197652672900797670322651712707187085343749451) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((875589196185495988112299874849653902692682331392605877373889551057761931619842106397695756532102533329728689505940611437051287986919097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (78112524011523591133620056070017641614947525105606500929852583442270664392606527649498282810639177442930571518923118918562509966361450198734029 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13760791026375716678874853541604529074689536591997672764694060214218065348503851773572757283897185234904656834275241706513299038011775960845779592036962570570421 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G016082P02AtanDown * q11EdgeS002G016082P02AtanH0) + ((q11EdgeS002G016082P02AtanDown * q11EdgeS002G016082P02AtanP6) / (13 : Rat))) = N3.frac (13760791026375716678874853541604529074689536591997672764694060214218065348503851773572757283897185234904656834275241706513299038011775960845779592036962570570421) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((49058893455 : Int) * 1099511627776 - (98117786909 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G016082P02AtanUp - q11EdgeS002G016082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((13760791026375716678874853541604529074689536591997672764694060214218065348503851773572757283897185234904656834275241706513299038011775960845779592036962570570421 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13760791026516335842323837411667113121905569768240118368030403839708516073750176643547893626255504423317151830116136110625662799340101414910253132848584411548341 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G016082P02AtanDown * q11EdgeS002G016082P02AtanH0) + ((q11EdgeS002G016082P02AtanDown * q11EdgeS002G016082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G016082P02AtanUp - q11EdgeS002G016082P02AtanDown)) = N3.frac (13760791026516335842323837411667113121905569768240118368030403839708516073750176643547893626255504423317151830116136110625662799340101414910253132848584411548341) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G016082P02AtanSeries.lo = N3.frac (13760791026375175359083453683117973087700971369741281178345078361166621470100596837868516520660574211804779104775562197652672900797670322651712707187085343749451) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7964947b21d47ee0
  have hBridge52 : q11EdgeS002G016082P02AtanSeries.hi = N3.frac (13760791026516335842323837411667113121905569768240118368030403839708516073750176643547893626255504423317151830116136110625662799340101414910253132848584411548341) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ead7cc0d5c4a32e
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (13760791026375175359083453683117973087700971369741281178345078361166621470100596837868516520660574211804779104775562197652672900797670322651712707187085343749451 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13760791026375175359083453683117973087700971369741281178345078361166621470100596837868516520660574211804779104775562197652672900797670322651712707187085343749451 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G016082P02AtanDown * q11EdgeS002G016082P02AtanH0) - ((q11EdgeS002G016082P02AtanDown * q11EdgeS002G016082P02AtanP6) / (13 : Rat))) = q11EdgeS002G016082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (13760791026516335842323837411667113121905569768240118368030403839708516073750176643547893626255504423317151830116136110625662799340101414910253132848584411548341 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13760791026516335842323837411667113121905569768240118368030403839708516073750176643547893626255504423317151830116136110625662799340101414910253132848584411548341 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G016082P02AtanDown * q11EdgeS002G016082P02AtanH0) + ((q11EdgeS002G016082P02AtanDown * q11EdgeS002G016082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G016082P02AtanUp - q11EdgeS002G016082P02AtanDown)) = q11EdgeS002G016082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_46045c5ff34d5a9c : q11EdgeS002G016082P02AtanShifted.lo = N3.frac (13760791026375175359083453683117973087700971369741281178345078361166621470100596837868516520660574211804779104775562197652672900797670322651712707187085343749451) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G016082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_efa23051e43b6789 : q11EdgeS002G016082P02AtanShifted.hi = N3.frac (13760791026516335842323837411667113121905569768240118368030403839708516073750176643547893626255504423317151830116136110625662799340101414910253132848584411548341) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G016082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P02AtanShifted_exact : atanS q11EdgeS002G016082P02AtanReduced = q11EdgeS002G016082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G016082P02AtanReduced q11EdgeS002G016082P02AtanRatio q11EdgeS002G016082P02AtanIndex q11EdgeS002G016082P02AtanSeries q11EdgeS002G016082P02AtanShifted
    q11EdgeS002G016082P02AtanIndex_exact q11EdgeS002G016082P02AtanRatio_exact q11EdgeS002G016082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082P02AtanSeries.lo = N3.frac (13760791026375175359083453683117973087700971369741281178345078361166621470100596837868516520660574211804779104775562197652672900797670322651712707187085343749451) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7964947b21d47ee0
  have hBridge5 : q11EdgeS002G016082P02AtanSeries.hi = N3.frac (13760791026516335842323837411667113121905569768240118368030403839708516073750176643547893626255504423317151830116136110625662799340101414910253132848584411548341) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ead7cc0d5c4a32e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (13760791026375175359083453683117973087700971369741281178345078361166621470100596837868516520660574211804779104775562197652672900797670322651712707187085343749451 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13760791026375175359083453683117973087700971369741281178345078361166621470100596837868516520660574211804779104775562197652672900797670322651712707187085343749451 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G016082P02AtanSeries.lo) = N3.frac (13760791026375175359083453683117973087700971369741281178345078361166621470100596837868516520660574211804779104775562197652672900797670322651712707187085343749451) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (13760791026516335842323837411667113121905569768240118368030403839708516073750176643547893626255504423317151830116136110625662799340101414910253132848584411548341 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13760791026516335842323837411667113121905569768240118368030403839708516073750176643547893626255504423317151830116136110625662799340101414910253132848584411548341 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G016082P02AtanSeries.hi) = N3.frac (13760791026516335842323837411667113121905569768240118368030403839708516073750176643547893626255504423317151830116136110625662799340101414910253132848584411548341) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G016082P02AtanShifted.lo = N3.frac (13760791026375175359083453683117973087700971369741281178345078361166621470100596837868516520660574211804779104775562197652672900797670322651712707187085343749451) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_46045c5ff34d5a9c
  have hBridge17 : q11EdgeS002G016082P02AtanShifted.hi = N3.frac (13760791026516335842323837411667113121905569768240118368030403839708516073750176643547893626255504423317151830116136110625662799340101414910253132848584411548341) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_efa23051e43b6789
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (13760791026375175359083453683117973087700971369741281178345078361166621470100596837868516520660574211804779104775562197652672900797670322651712707187085343749451 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13760791026375175359083453683117973087700971369741281178345078361166621470100596837868516520660574211804779104775562197652672900797670322651712707187085343749451 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G016082P02AtanSeries.lo) = q11EdgeS002G016082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (13760791026516335842323837411667113121905569768240118368030403839708516073750176643547893626255504423317151830116136110625662799340101414910253132848584411548341 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13760791026516335842323837411667113121905569768240118368030403839708516073750176643547893626255504423317151830116136110625662799340101414910253132848584411548341 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G016082P02AtanSeries.hi) = q11EdgeS002G016082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G016082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e498a7e62c8e5baf : q11EdgeS002G016082P02AtanPositive.lo = N3.frac (4369808336183654869959059106972861621891532891364569089042796870613520545519134532114206738965951278141170207307035674145075651148966579472079073242452564719269703520403811807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G016082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_30f3bed1cf9ad673 : q11EdgeS002G016082P02AtanPositive.hi = N3.frac (4369808336186347292520961072210490526629634806766702851085130087495831080646106994233822467102687170507236653093980291684393176619871964115333273711185725851132982724980937249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G016082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P02AtanPositive_exact : atanP q11EdgeS002G016082P02AtanMagnitude = q11EdgeS002G016082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G016082P02AtanMagnitude q11EdgeS002G016082P02AtanReduced q11EdgeS002G016082P02AtanShifted q11EdgeS002G016082P02AtanPositive
    q11EdgeS002G016082P02AtanReduced_exact q11EdgeS002G016082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082P02AtanMagnitude = N3.frac (148658207298149045741) (13265902731250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13265902731250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13265902731249999999 rfl
  have hInt7 : (1 : Int) * 13265902731250000000 < (148658207298149045741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 135392304566899045740 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G016082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G016082P02AtanShifted.lo = N3.frac (13760791026375175359083453683117973087700971369741281178345078361166621470100596837868516520660574211804779104775562197652672900797670322651712707187085343749451) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_46045c5ff34d5a9c
  have hBridge24 : q11EdgeS002G016082P02AtanShifted.hi = N3.frac (13760791026516335842323837411667113121905569768240118368030403839708516073750176643547893626255504423317151830116136110625662799340101414910253132848584411548341) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_efa23051e43b6789
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (13760791026516335842323837411667113121905569768240118368030403839708516073750176643547893626255504423317151830116136110625662799340101414910253132848584411548341 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4369808336183654869959059106972861621891532891364569089042796870613520545519134532114206738965951278141170207307035674145075651148966579472079073242452564719269703520403811807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G016082P02AtanShifted.hi) = N3.frac (4369808336183654869959059106972861621891532891364569089042796870613520545519134532114206738965951278141170207307035674145075651148966579472079073242452564719269703520403811807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (13760791026375175359083453683117973087700971369741281178345078361166621470100596837868516520660574211804779104775562197652672900797670322651712707187085343749451 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4369808336186347292520961072210490526629634806766702851085130087495831080646106994233822467102687170507236653093980291684393176619871964115333273711185725851132982724980937249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G016082P02AtanShifted.lo) = N3.frac (4369808336186347292520961072210490526629634806766702851085130087495831080646106994233822467102687170507236653093980291684393176619871964115333273711185725851132982724980937249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G016082P02AtanPositive.lo = N3.frac (4369808336183654869959059106972861621891532891364569089042796870613520545519134532114206738965951278141170207307035674145075651148966579472079073242452564719269703520403811807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e498a7e62c8e5baf
  have hBridge46 : q11EdgeS002G016082P02AtanPositive.hi = N3.frac (4369808336186347292520961072210490526629634806766702851085130087495831080646106994233822467102687170507236653093980291684393176619871964115333273711185725851132982724980937249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_30f3bed1cf9ad673
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4369808336183654869959059106972861621891532891364569089042796870613520545519134532114206738965951278141170207307035674145075651148966579472079073242452564719269703520403811807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4369808336183654869959059106972861621891532891364569089042796870613520545519134532114206738965951278141170207307035674145075651148966579472079073242452564719269703520403811807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G016082P02AtanShifted.hi) = q11EdgeS002G016082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4369808336186347292520961072210490526629634806766702851085130087495831080646106994233822467102687170507236653093980291684393176619871964115333273711185725851132982724980937249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4369808336186347292520961072210490526629634806766702851085130087495831080646106994233822467102687170507236653093980291684393176619871964115333273711185725851132982724980937249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G016082P02AtanShifted.lo) = q11EdgeS002G016082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G016082P02AtanValue_exact : atanI q11EdgeS002G016082P02AtanArgument = q11EdgeS002G016082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G016082P02AtanArgument q11EdgeS002G016082P02AtanMagnitude q11EdgeS002G016082P02AtanPositive q11EdgeS002G016082P02AtanValue
    q11EdgeS002G016082P02AtanMagnitude_exact q11EdgeS002G016082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082P02AtanArgument = N3.frac (148658207298149045741) (13265902731250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13265902731250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13265902731249999999 rfl
  have hInt7 : (0 : Int) * 13265902731250000000 ≤ (148658207298149045741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148658207298149045741 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G016082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G016082P02AtanPositive.lo = N3.frac (4369808336183654869959059106972861621891532891364569089042796870613520545519134532114206738965951278141170207307035674145075651148966579472079073242452564719269703520403811807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e498a7e62c8e5baf
  have hBridge10 : q11EdgeS002G016082P02AtanPositive.hi = N3.frac (4369808336186347292520961072210490526629634806766702851085130087495831080646106994233822467102687170507236653093980291684393176619871964115333273711185725851132982724980937249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_30f3bed1cf9ad673
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1629250250654 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4369808336183654869959059106972861621891532891364569089042796870613520545519134532114206738965951278141170207307035674145075651148966579472079073242452564719269703520403811807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1946975051007761087095250537520405834925014671216675997850338383285579094541511115727009000663582742821951043364229466335416060528952463627303950094799878080112748749737951232 rfl
  have hInt13 : (4369808336183654869959059106972861621891532891364569089042796870613520545519134532114206738965951278141170207307035674145075651148966579472079073242452564719269703520403811807 : Int) * 1099511627776 < ((1629250250654 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1002022547645873123599632060351578241306958148063521070995158810232227842639460190767329025512824312355282770366289401636787765893235686974439720410468960319887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G016082P02AtanPositive.lo) = N3.frac (1629250250654) 1099511627776 := root129_rdn_cert (1629250250654 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1629250250656 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4369808336186347292520961072210490526629634806766702851085130087495831080646106994233822467102687170507236653093980291684393176619871964115333273711185725851132982724980937249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1958327366051784797359091634866897731076580178788916444268541487138890825225728272466635493304825561023050949850482709002732631694583328151780468274619737785878453218101428223 rfl
  have hInt17 : (4369808336186347292520961072210490526629634806766702851085130087495831080646106994233822467102687170507236653093980291684393176619871964115333273711185725851132982724980937249 : Int) * 1099511627776 ≤ (1629250250656 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 990670232601849413335790963005086345155392640491280624576955706378916111955243034027702532871581494154182863880036158969471194727604822449963202230649100614121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G016082P02AtanPositive.hi) = N3.frac (1629250250656) 1099511627776 := root129_rup_cert (1629250250656 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G016082P02AtanValue.lo = N3.frac (814625125327) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G016082P02AtanValue.hi = N3.frac (50914070333) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1629250250654 : Int) * 549755813888 = (814625125327 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G016082P02AtanPositive.lo) = q11EdgeS002G016082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1629250250656 : Int) * 34359738368 = (50914070333 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G016082P02AtanPositive.hi) = q11EdgeS002G016082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G016082P02 : EV := ⟨⟨((-58766752843 : Rat) / 137438953472), ((-470134022741 : Rat) / 1099511627776)⟩, ⟨((88211397777 : Rat) / 137438953472), ((705691182217 : Rat) / 1099511627776)⟩, ⟨((814625125327 : Rat) / 549755813888), ((50914070333 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS002G016082P02AtU_exact : edge q11EdgeS002G016082P02U q11EdgeS002G016082Y = q11EdgeS002G016082P02 := by
  refine q11Edge082_exact q11EdgeS002G016082P02U q11EdgeS002G016082Y q11EdgeS002G016082P02LogArgument q11EdgeS002G016082P02AtanArgument q11EdgeS002G016082P02LogValue q11EdgeS002G016082P02AtanValue q11EdgeS002G016082P02
    q11EdgeS002G016082P02LogArgument_exact q11EdgeS002G016082P02AtanArgument_exact q11EdgeS002G016082P02LogValue_exact q11EdgeS002G016082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082P02U = N3.frac (148658207298149045741) (78554548910875045000) := rfl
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
  have hInt18 : (0 : Int) * 78554548910875045000 ≤ (148658207298149045741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148658207298149045741 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G016082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15710909782175009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15710909782175008 rfl
  have hInt22 : (0 : Int) * 15710909782175009 ≤ (2653180546250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2653180546250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G016082P02LogValue.lo = N3.frac (88211397777) (68719476736) := rfl
  have hBridge25 : q11EdgeS002G016082P02LogValue.hi = N3.frac (705691182217) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (88211397777 : Int) * (137438953472 : Int) = (88211397777 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P02LogValue.lo) = N3.frac (88211397777) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (705691182217 : Int) * (1099511627776 : Int) = (705691182217 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P02LogValue.hi) = N3.frac (705691182217) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G016082P02AtanValue.lo = N3.frac (814625125327) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G016082P02AtanValue.hi = N3.frac (50914070333) (34359738368) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((88211397777 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-49227555695 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P02LogValue.lo) - (1 : Rat)) = N3.frac (-49227555695) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2159290998555140716912181248000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (148658207298149045741 : Int) * (-49227555695 : Int) * (2159290998555140716912181248000 : Int) = (-1463616035857697523925236008999 : Int) * 78554548910875045000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS002G016082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P02LogValue.lo) - (1 : Rat))) = N3.frac (-1463616035857697523925236008999) (2159290998555140716912181248000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (539822749638785179228045312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2653180546250000 : Int) * (814625125327 : Int) * (539822749638785179228045312 : Int) = (135084220937754035617109375 : Int) * 15710909782175009 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G016082Y * q11EdgeS002G016082P02AtanValue.lo) = N3.frac (135084220937754035617109375) (539822749638785179228045312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2159290998555140716912181248000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (539822749638785179228045312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2159290998555140716912181248000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1463616035857697523925236008999 : Int) * 539822749638785179228045312 + (135084220937754035617109375 : Int) * 2159290998555140716912181248000) * (2159290998555140716912181248000 : Int) = (-923279152106681381456798508999 : Int) * 2159290998555140716912181248000 * 539822749638785179228045312 := rfl
  have hBridge57 : ((q11EdgeS002G016082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082P02AtanValue.lo)) = N3.frac (-923279152106681381456798508999) (2159290998555140716912181248000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((705691182217 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-393820445559 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P02LogValue.hi) - (1 : Rat)) = N3.frac (-393820445559) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (86371639942205628676487249920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (148658207298149045741 : Int) * (-393820445559 : Int) * (86371639942205628676487249920000 : Int) = (-58544641434159242749711291314219 : Int) * 78554548910875045000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G016082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P02LogValue.hi) - (1 : Rat))) = N3.frac (-58544641434159242749711291314219) (86371639942205628676487249920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (33738921852424073701752832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2653180546250000 : Int) * (50914070333 : Int) * (33738921852424073701752832 : Int) = (8442763808619991212578125 : Int) * 15710909782175009 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS002G016082Y * q11EdgeS002G016082P02AtanValue.hi) = N3.frac (8442763808619991212578125) (33738921852424073701752832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (86371639942205628676487249920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (33738921852424073701752832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (86371639942205628676487249920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-58544641434159242749711291314219 : Int) * 33738921852424073701752832 + (8442763808619991212578125 : Int) * 86371639942205628676487249920000) * (86371639942205628676487249920000 : Int) = (-36931166084092065245511291314219 : Int) * 86371639942205628676487249920000 * 33738921852424073701752832 := rfl
  have hBridge77 : ((q11EdgeS002G016082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082P02AtanValue.hi)) = N3.frac (-36931166084092065245511291314219) (86371639942205628676487249920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2159290998555140716912181248000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-470134022744 : Int) * 2159290998555140716912181248000 ≤ (-923279152106681381456798508999 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1174651611954973446742030155776 rfl
  have hInt80 : (-923279152106681381456798508999 : Int) * 1099511627776 < ((-470134022744 : Int)+1) * 2159290998555140716912181248000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 984639386600167270170151092223 rfl
  have hBridge81 : (rdn ((q11EdgeS002G016082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082P02AtanValue.lo))) = N3.frac (-470134022744) 1099511627776 := root129_rdn_cert (-470134022744 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (86371639942205628676487249920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-470134022741 : Int)-1) * 86371639942205628676487249920000 < (-36931166084092065245511291314219 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66866240694347124277654696493055 rfl
  have hInt84 : (-36931166084092065245511291314219 : Int) * 1099511627776 ≤ (-470134022741 : Int) * 86371639942205628676487249920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19505399247858504398832553426944 rfl
  have hBridge85 : (rup ((q11EdgeS002G016082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082P02AtanValue.hi))) = N3.frac (-470134022741) 1099511627776 := root129_rup_cert (-470134022741 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G016082P02.g.lo = N3.frac (-58766752843) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-470134022744 : Int) * 137438953472 = (-58766752843 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G016082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082P02AtanValue.lo))) = q11EdgeS002G016082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G016082P02.g.hi = N3.frac (-470134022741) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-470134022741 : Int) * 1099511627776 = (-470134022741 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G016082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082P02AtanValue.hi))) = q11EdgeS002G016082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G016082P02.l.lo = N3.frac (88211397777) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (88211397777 : Int) * 137438953472 = (88211397777 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P02LogValue.lo) = q11EdgeS002G016082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G016082P02.l.hi = N3.frac (705691182217) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (705691182217 : Int) * 1099511627776 = (705691182217 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P02LogValue.hi) = q11EdgeS002G016082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G016082P02.a.lo = N3.frac (814625125327) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (814625125327 : Int) * 549755813888 = (814625125327 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G016082P02AtanValue.lo = q11EdgeS002G016082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G016082P02.a.hi = N3.frac (50914070333) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (50914070333 : Int) * 34359738368 = (50914070333 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS002G016082P02AtanValue.hi = q11EdgeS002G016082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G016082P02_exact : edge (q11EdgeS002G016082X - pinnedEdge 2) q11EdgeS002G016082Y = q11EdgeS002G016082P02 := by
  rw [q11EdgeS002G016082P02U_exact]
  exact q11EdgeS002G016082P02AtU_exact

end Li2Lean.P0.Q11Data
end
