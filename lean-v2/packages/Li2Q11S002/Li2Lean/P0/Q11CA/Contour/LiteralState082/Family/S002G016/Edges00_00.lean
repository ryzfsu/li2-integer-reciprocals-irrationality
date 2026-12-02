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
def q11EdgeS002G016082P00U : Rat := ((168296844525867806991 : Rat) / 78554548910875045000)
def q11EdgeS002G016082P00LogArgument : Rat := ((28499812052639107041836385737523628474081 : Rat) / 6170817154591059718602667603752025000000)
def q11EdgeS002G016082P00AtanArgument : Rat := ((168296844525867806991 : Rat) / 13265902731250000000)
theorem q11EdgeS002G016082P00U_exact : q11EdgeS002G016082X - pinnedEdge 0 = q11EdgeS002G016082P00U := by
  have hBridge1 : q11EdgeS002G016082X = N3.frac (187935481753586568241) (78554548910875045000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187935481753586568241 : Int) * 32 - (8 : Int) * 78554548910875045000) * (78554548910875045000 : Int) = (168296844525867806991 : Int) * 78554548910875045000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G016082X - pinnedEdge 0) = N3.frac (168296844525867806991) (78554548910875045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G016082P00U = N3.frac (168296844525867806991) (78554548910875045000) := rfl
  have hInt9 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (168296844525867806991 : Int) * 78554548910875045000 = (168296844525867806991 : Int) * 78554548910875045000 := rfl
  have hBridge12 : (q11EdgeS002G016082X - pinnedEdge 0) = q11EdgeS002G016082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G016082P00LogArgument_exact : q11EdgeS002G016082P00U ^ 2 + q11EdgeS002G016082Y ^ 2 = q11EdgeS002G016082P00LogArgument := by
  have hBridge1 : q11EdgeS002G016082P00U = N3.frac (168296844525867806991) (78554548910875045000) := rfl
  have hInt2 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (168296844525867806991 : Int) * (168296844525867806991 : Int) * (6170817154591059718602667603752025000000 : Int) = (28323827877364120832109823237523628474081 : Int) * 78554548910875045000 * 78554548910875045000 := rfl
  have hBridge6 : (q11EdgeS002G016082P00U * q11EdgeS002G016082P00U) = N3.frac (28323827877364120832109823237523628474081) (6170817154591059718602667603752025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P00U ^ 2) = (q11EdgeS002G016082P00U * q11EdgeS002G016082P00U) := pow_two q11EdgeS002G016082P00U
  have hBridge8 : (q11EdgeS002G016082P00U ^ 2) = N3.frac (28323827877364120832109823237523628474081) (6170817154591059718602667603752025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((28323827877364120832109823237523628474081 : Int) * 246832686183642388744106704150081 + (7039367010999448389062500000000 : Int) * 6170817154591059718602667603752025000000) * (6170817154591059718602667603752025000000 : Int) = (28499812052639107041836385737523628474081 : Int) * 6170817154591059718602667603752025000000 * 246832686183642388744106704150081 := rfl
  have hBridge21 : ((q11EdgeS002G016082P00U ^ 2) + (q11EdgeS002G016082Y ^ 2)) = N3.frac (28499812052639107041836385737523628474081) (6170817154591059718602667603752025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G016082P00LogArgument = N3.frac (28499812052639107041836385737523628474081) (6170817154591059718602667603752025000000) := rfl
  have hInt23 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28499812052639107041836385737523628474081 : Int) * 6170817154591059718602667603752025000000 = (28499812052639107041836385737523628474081 : Int) * 6170817154591059718602667603752025000000 := rfl
  have hBridge26 : ((q11EdgeS002G016082P00U ^ 2) + (q11EdgeS002G016082Y ^ 2)) = q11EdgeS002G016082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G016082P00AtanArgument_exact : q11EdgeS002G016082P00U / q11EdgeS002G016082Y = q11EdgeS002G016082P00AtanArgument := by
  have hBridge1 : q11EdgeS002G016082P00U = N3.frac (168296844525867806991) (78554548910875045000) := rfl
  have hBridge2 : q11EdgeS002G016082Y = N3.frac (2653180546250000) (15710909782175009) := rfl
  have hInt3 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2653180546250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (168296844525867806991 : Int) * 15710909782175009 * (13265902731250000000 : Int) = (168296844525867806991 : Int) * 78554548910875045000 * (2653180546250000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G016082P00U / q11EdgeS002G016082Y) = N3.frac (168296844525867806991) (13265902731250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G016082P00AtanArgument = N3.frac (168296844525867806991) (13265902731250000000) := rfl
  have hInt10 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (168296844525867806991 : Int) * 13265902731250000000 = (168296844525867806991 : Int) * 13265902731250000000 := rfl
  have hBridge13 : (q11EdgeS002G016082P00U / q11EdgeS002G016082Y) = q11EdgeS002G016082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G016082P00LogK : Int := 2
def q11EdgeS002G016082P00LogDown : Rat := ((1269518848001 : Rat) / 1099511627776)
def q11EdgeS002G016082P00LogUp : Rat := ((634759424001 : Rat) / 549755813888)
def q11EdgeS002G016082P00LogY : Rat := ((170007220225 : Rat) / 2369030475777)
theorem q11EdgeS002G016082P00LogK_exact : logRed q11EdgeS002G016082P00LogArgument = q11EdgeS002G016082P00LogK := by
  have hBridge1 : q11EdgeS002G016082P00LogArgument = N3.frac (28499812052639107041836385737523628474081) (6170817154591059718602667603752025000000) := rfl
  have hInt2 : (6170817154591059718602667603752025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2150304233690565167527967098313877220321 : Int) * 28499812052639107041836385737523628474081 + (-9931142826129728765227330635777053520603 : Int) * 6170817154591059718602667603752025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G016082P00LogArgument.num = (28499812052639107041836385737523628474081 : Int) ∧ q11EdgeS002G016082P00LogArgument.den = (6170817154591059718602667603752025000000 : Nat) := N3.canonical hInt2 (2150304233690565167527967098313877220321) (-9931142826129728765227330635777053520603) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 28499812052639107041836385737523628474081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (28499812052639107041836385737523628474081 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 28499812052639107041836385737523628474081 = 134 := N3.log2 hInt5 hInt6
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
  have hInt21 : (28499812052639107041836385737523628474081 : Int) * 1 * (24683268618364238874410670415008100000000 : Int) = (28499812052639107041836385737523628474081 : Int) * 6170817154591059718602667603752025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G016082P00LogArgument / pow2z (2 : Int)) = N3.frac (28499812052639107041836385737523628474081) (24683268618364238874410670415008100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (28499812052639107041836385737523628474081 : Int) * 3 ≤ (4 : Int) * 24683268618364238874410670415008100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13233638315539634372133524447461514577757 rfl
  have hBridge42 : (q11EdgeS002G016082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (24683268618364238874410670415008100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24683268618364238874410670415008099999999 rfl
  have hInt45 : (2 : Int) * 24683268618364238874410670415008100000000 ≤ (28499812052639107041836385737523628474081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36132898921188843376687816382554685422243 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G016082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G016082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G016082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 28499812052639107041836385737523628474081 : Int) - (Nat.log2 6170817154591059718602667603752025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G016082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G016082P00LogDown_exact : rdn (q11EdgeS002G016082P00LogArgument / pow2z q11EdgeS002G016082P00LogK) = q11EdgeS002G016082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G016082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G016082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G016082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P00LogArgument = N3.frac (28499812052639107041836385737523628474081) (6170817154591059718602667603752025000000) := rfl
  have hInt10 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24683268618364238874410670415008100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28499812052639107041836385737523628474081 : Int) * 1 * (24683268618364238874410670415008100000000 : Int) = (28499812052639107041836385737523628474081 : Int) * 6170817154591059718602667603752025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P00LogArgument / pow2z q11EdgeS002G016082P00LogK) = N3.frac (28499812052639107041836385737523628474081) (24683268618364238874410670415008100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24683268618364238874410670415008100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1269518848001 : Int) * 24683268618364238874410670415008100000000 ≤ (28499812052639107041836385737523628474081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22284931387613391486059333714855235673856 rfl
  have hInt18 : (28499812052639107041836385737523628474081 : Int) * 1099511627776 < ((1269518848001 : Int)+1) * 24683268618364238874410670415008100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2398337230750847388351336700152864326143 rfl
  have hBridge19 : (rdn (q11EdgeS002G016082P00LogArgument / pow2z q11EdgeS002G016082P00LogK)) = N3.frac (1269518848001) 1099511627776 := root129_rdn_cert (1269518848001 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G016082P00LogDown = N3.frac (1269518848001) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1269518848001 : Int) * 1099511627776 = (1269518848001 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G016082P00LogArgument / pow2z q11EdgeS002G016082P00LogK)) = q11EdgeS002G016082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G016082P00LogUp_exact : rup (q11EdgeS002G016082P00LogArgument / pow2z q11EdgeS002G016082P00LogK) = q11EdgeS002G016082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G016082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G016082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G016082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P00LogArgument = N3.frac (28499812052639107041836385737523628474081) (6170817154591059718602667603752025000000) := rfl
  have hInt10 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24683268618364238874410670415008100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28499812052639107041836385737523628474081 : Int) * 1 * (24683268618364238874410670415008100000000 : Int) = (28499812052639107041836385737523628474081 : Int) * 6170817154591059718602667603752025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P00LogArgument / pow2z q11EdgeS002G016082P00LogK) = N3.frac (28499812052639107041836385737523628474081) (24683268618364238874410670415008100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24683268618364238874410670415008100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1269518848002 : Int)-1) * 24683268618364238874410670415008100000000 < (28499812052639107041836385737523628474081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22284931387613391486059333714855235673855 rfl
  have hInt18 : (28499812052639107041836385737523628474081 : Int) * 1099511627776 ≤ (1269518848002 : Int) * 24683268618364238874410670415008100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2398337230750847388351336700152864326144 rfl
  have hBridge19 : (rup (q11EdgeS002G016082P00LogArgument / pow2z q11EdgeS002G016082P00LogK)) = N3.frac (1269518848002) 1099511627776 := root129_rup_cert (1269518848002 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G016082P00LogUp = N3.frac (634759424001) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1269518848002 : Int) * 549755813888 = (634759424001 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G016082P00LogArgument / pow2z q11EdgeS002G016082P00LogK)) = q11EdgeS002G016082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G016082P00LogY_exact : logCoordinate q11EdgeS002G016082P00LogDown = q11EdgeS002G016082P00LogY := by
  have hBridge1 : q11EdgeS002G016082P00LogDown = N3.frac (1269518848001) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1269518848001 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (170007220225 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G016082P00LogDown - (1 : Rat)) = N3.frac (170007220225) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1269518848001 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2369030475777 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G016082P00LogDown + (1 : Rat)) = N3.frac (2369030475777) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2369030475777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2369030475777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (170007220225 : Int) * 1099511627776 * (2369030475777 : Int) = (170007220225 : Int) * 1099511627776 * (2369030475777 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G016082P00LogDown - (1 : Rat)) / (q11EdgeS002G016082P00LogDown + (1 : Rat))) = N3.frac (170007220225) (2369030475777) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G016082P00LogDown = ((q11EdgeS002G016082P00LogDown - (1 : Rat)) / (q11EdgeS002G016082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G016082P00LogDown = N3.frac (170007220225) (2369030475777) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G016082P00LogY = N3.frac (170007220225) (2369030475777) := rfl
  have hInt23 : (2369030475777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2369030475777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (170007220225 : Int) * 2369030475777 = (170007220225 : Int) * 2369030475777 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G016082P00LogDown = q11EdgeS002G016082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G016082P00LogH0 : Rat := ((6817165479010774649653054738441432684357636450021819385786134109797352285009189551929388578586135024432559445978717390660196 : Rat) / 6805446935583821946735222725735042787763313138401170767155933932954400356834954436308076069946626165628191220941432798739571)
def q11EdgeS002G016082P00LogH1 : Rat := ((405451490397238130029066779950969369750159654472568880845428531767694086265223428590192088090101233 : Rat) / 1212593837365396194068525331132592739003480051026409056798015012604866425560152824977700810949827699)
def q11EdgeS002G016082P00LogH2 : Rat := ((216857808768855248921004365827133518170767092766809106315954147906351793056 : Rat) / 1080299228202266803379235163394611191339048144248189912419526899381750574655)
def q11EdgeS002G016082P00LogH3 : Rat := ((5521767132738622501842171210554032105322815437577 : Rat) / 38497521148220783325862539383983112534324059495539)
def q11EdgeS002G016082P00LogH4 : Rat := ((765376314087899674848724 : Rat) / 6859484371862465424587891)
def q11EdgeS002G016082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G016082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G016082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G016082P00LogP1 : Rat := ((28902454928631649050625 : Rat) / 5612305395160198983753729)
def q11EdgeS002G016082P00LogP2 : Rat := ((835351900901583901616405085983155463812890625 : Rat) / 31497971848544277266614804950531637528083321405441)
def q11EdgeS002G016082P00LogP3 : Rat := ((24143720665354800515420808896032901035555687957915443905918212890625 : Rat) / 176776237342189113280238481282754558582753332695158349305013492626104639489)
def q11EdgeS002G016082P00LogP4 : Rat := ((697812798339889651262207651145244174796781532905556807993849455622796337241259918212890625 : Rat) / 992122230571687795146975270926666786457392769021607410107466828494890711821943220436300663504404481)
def q11EdgeS002G016082P00LogP5 : Rat := ((20168502952640986661684960821289203139406036491259803131351111147911527725922315022607206756574287509918212890625 : Rat) / 5568092947295854320056091321055944099079074385964594264036673217871782110137689993342971329956330499150338271679354108059649)
def q11EdgeS002G016082P00LogP6 : Rat := ((582919247566680451297361953234073650155326715831328318418127114453373602960209217609894289816397429999197735220523290693759918212890625 : Rat) / 31249838088861976693187959615036451477469750094060899310106724711478829349234736328751204465439030493034052416153436356801676609888990765650658181121)
theorem q11EdgeS002G016082P00LogH6_exact : hsum (q11EdgeS002G016082P00LogY ^ 2) 6 0 = q11EdgeS002G016082P00LogH6 := by
  have hBridge1 : q11EdgeS002G016082P00LogY = N3.frac (170007220225) (2369030475777) := rfl
  have hInt2 : (2369030475777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2369030475777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5612305395160198983753729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (170007220225 : Int) * (170007220225 : Int) * (5612305395160198983753729 : Int) = (28902454928631649050625 : Int) * 2369030475777 * 2369030475777 := rfl
  have hBridge6 : (q11EdgeS002G016082P00LogY * q11EdgeS002G016082P00LogY) = N3.frac (28902454928631649050625) (5612305395160198983753729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P00LogY ^ 2) = (q11EdgeS002G016082P00LogY * q11EdgeS002G016082P00LogY) := pow_two q11EdgeS002G016082P00LogY
  have hBridge8 : (q11EdgeS002G016082P00LogY ^ 2) = N3.frac (28902454928631649050625) (5612305395160198983753729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G016082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G016082P00LogH5_exact : hsum (q11EdgeS002G016082P00LogY ^ 2) 5 1 = q11EdgeS002G016082P00LogH5 := by
  have hBridge1 : q11EdgeS002G016082P00LogY = N3.frac (170007220225) (2369030475777) := rfl
  have hInt2 : (2369030475777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2369030475777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5612305395160198983753729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (170007220225 : Int) * (170007220225 : Int) * (5612305395160198983753729 : Int) = (28902454928631649050625 : Int) * 2369030475777 * 2369030475777 := rfl
  have hBridge6 : (q11EdgeS002G016082P00LogY * q11EdgeS002G016082P00LogY) = N3.frac (28902454928631649050625) (5612305395160198983753729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P00LogY ^ 2) = (q11EdgeS002G016082P00LogY * q11EdgeS002G016082P00LogY) := pow_two q11EdgeS002G016082P00LogY
  have hBridge8 : (q11EdgeS002G016082P00LogY ^ 2) = N3.frac (28902454928631649050625) (5612305395160198983753729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5612305395160198983753729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28902454928631649050625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5612305395160198983753729 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G016082P00LogY ^ 2) * q11EdgeS002G016082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G016082P00LogY ^ 2) * q11EdgeS002G016082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G016082P00LogY ^ 2) * q11EdgeS002G016082P00LogH6)) = q11EdgeS002G016082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082P00LogY ^ 2) 5 0 q11EdgeS002G016082P00LogH6 q11EdgeS002G016082P00LogH5 q11EdgeS002G016082P00LogH6_exact hBridge32
theorem q11EdgeS002G016082P00LogH4_exact : hsum (q11EdgeS002G016082P00LogY ^ 2) 4 2 = q11EdgeS002G016082P00LogH4 := by
  have hBridge1 : q11EdgeS002G016082P00LogY = N3.frac (170007220225) (2369030475777) := rfl
  have hInt2 : (2369030475777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2369030475777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5612305395160198983753729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (170007220225 : Int) * (170007220225 : Int) * (5612305395160198983753729 : Int) = (28902454928631649050625 : Int) * 2369030475777 * 2369030475777 := rfl
  have hBridge6 : (q11EdgeS002G016082P00LogY * q11EdgeS002G016082P00LogY) = N3.frac (28902454928631649050625) (5612305395160198983753729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P00LogY ^ 2) = (q11EdgeS002G016082P00LogY * q11EdgeS002G016082P00LogY) := pow_two q11EdgeS002G016082P00LogY
  have hBridge8 : (q11EdgeS002G016082P00LogY ^ 2) = N3.frac (28902454928631649050625) (5612305395160198983753729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P00LogH4 = N3.frac (765376314087899674848724) (6859484371862465424587891) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5612305395160198983753729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61735359346762188821291019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28902454928631649050625 : Int) * (1 : Int) * (61735359346762188821291019 : Int) = (28902454928631649050625 : Int) * 5612305395160198983753729 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G016082P00LogY ^ 2) * q11EdgeS002G016082P00LogH5) = N3.frac (28902454928631649050625) (61735359346762188821291019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61735359346762188821291019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6859484371862465424587891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61735359346762188821291019 + (28902454928631649050625 : Int) * 9) * (6859484371862465424587891 : Int) = (765376314087899674848724 : Int) * 9 * 61735359346762188821291019 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G016082P00LogY ^ 2) * q11EdgeS002G016082P00LogH5)) = N3.frac (765376314087899674848724) (6859484371862465424587891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6859484371862465424587891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6859484371862465424587891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (765376314087899674848724 : Int) * 6859484371862465424587891 = (765376314087899674848724 : Int) * 6859484371862465424587891 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G016082P00LogY ^ 2) * q11EdgeS002G016082P00LogH5)) = q11EdgeS002G016082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082P00LogY ^ 2) 4 1 q11EdgeS002G016082P00LogH5 q11EdgeS002G016082P00LogH4 q11EdgeS002G016082P00LogH5_exact hBridge32
theorem q11EdgeS002G016082P00LogH3_exact : hsum (q11EdgeS002G016082P00LogY ^ 2) 3 3 = q11EdgeS002G016082P00LogH3 := by
  have hBridge1 : q11EdgeS002G016082P00LogY = N3.frac (170007220225) (2369030475777) := rfl
  have hInt2 : (2369030475777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2369030475777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5612305395160198983753729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (170007220225 : Int) * (170007220225 : Int) * (5612305395160198983753729 : Int) = (28902454928631649050625 : Int) * 2369030475777 * 2369030475777 := rfl
  have hBridge6 : (q11EdgeS002G016082P00LogY * q11EdgeS002G016082P00LogY) = N3.frac (28902454928631649050625) (5612305395160198983753729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P00LogY ^ 2) = (q11EdgeS002G016082P00LogY * q11EdgeS002G016082P00LogY) := pow_two q11EdgeS002G016082P00LogY
  have hBridge8 : (q11EdgeS002G016082P00LogY ^ 2) = N3.frac (28902454928631649050625) (5612305395160198983753729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P00LogH3 = N3.frac (5521767132738622501842171210554032105322815437577) (38497521148220783325862539383983112534324059495539) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082P00LogH4 = N3.frac (765376314087899674848724) (6859484371862465424587891) := rfl
  have hInt19 : (5612305395160198983753729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6859484371862465424587891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38497521148220783325862539383983112534324059495539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28902454928631649050625 : Int) * (765376314087899674848724 : Int) * (38497521148220783325862539383983112534324059495539 : Int) = (22121254421367741004665584270730314705092652500 : Int) * 5612305395160198983753729 * 6859484371862465424587891 := rfl
  have hBridge23 : ((q11EdgeS002G016082P00LogY ^ 2) * q11EdgeS002G016082P00LogH4) = N3.frac (22121254421367741004665584270730314705092652500) (38497521148220783325862539383983112534324059495539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38497521148220783325862539383983112534324059495539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (38497521148220783325862539383983112534324059495539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38497521148220783325862539383983112534324059495539 + (22121254421367741004665584270730314705092652500 : Int) * 7) * (38497521148220783325862539383983112534324059495539 : Int) = (5521767132738622501842171210554032105322815437577 : Int) * 7 * 38497521148220783325862539383983112534324059495539 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G016082P00LogY ^ 2) * q11EdgeS002G016082P00LogH4)) = N3.frac (5521767132738622501842171210554032105322815437577) (38497521148220783325862539383983112534324059495539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38497521148220783325862539383983112534324059495539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38497521148220783325862539383983112534324059495539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5521767132738622501842171210554032105322815437577 : Int) * 38497521148220783325862539383983112534324059495539 = (5521767132738622501842171210554032105322815437577 : Int) * 38497521148220783325862539383983112534324059495539 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G016082P00LogY ^ 2) * q11EdgeS002G016082P00LogH4)) = q11EdgeS002G016082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082P00LogY ^ 2) 3 2 q11EdgeS002G016082P00LogH4 q11EdgeS002G016082P00LogH3 q11EdgeS002G016082P00LogH4_exact hBridge32
theorem q11EdgeS002G016082P00LogH2_exact : hsum (q11EdgeS002G016082P00LogY ^ 2) 2 4 = q11EdgeS002G016082P00LogH2 := by
  have hBridge1 : q11EdgeS002G016082P00LogY = N3.frac (170007220225) (2369030475777) := rfl
  have hInt2 : (2369030475777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2369030475777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5612305395160198983753729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (170007220225 : Int) * (170007220225 : Int) * (5612305395160198983753729 : Int) = (28902454928631649050625 : Int) * 2369030475777 * 2369030475777 := rfl
  have hBridge6 : (q11EdgeS002G016082P00LogY * q11EdgeS002G016082P00LogY) = N3.frac (28902454928631649050625) (5612305395160198983753729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P00LogY ^ 2) = (q11EdgeS002G016082P00LogY * q11EdgeS002G016082P00LogY) := pow_two q11EdgeS002G016082P00LogY
  have hBridge8 : (q11EdgeS002G016082P00LogY ^ 2) = N3.frac (28902454928631649050625) (5612305395160198983753729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P00LogH2 = N3.frac (216857808768855248921004365827133518170767092766809106315954147906351793056) (1080299228202266803379235163394611191339048144248189912419526899381750574655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082P00LogH3 = N3.frac (5521767132738622501842171210554032105322815437577) (38497521148220783325862539383983112534324059495539) := rfl
  have hInt19 : (5612305395160198983753729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (38497521148220783325862539383983112534324059495539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (216059845640453360675847032678922238267809628849637982483905379876350114931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28902454928631649050625 : Int) * (5521767132738622501842171210554032105322815437577 : Int) * (216059845640453360675847032678922238267809628849637982483905379876350114931 : Int) = (159592625680377649031466629642255980591492783434224766409753606000335625 : Int) * 5612305395160198983753729 * 38497521148220783325862539383983112534324059495539 := rfl
  have hBridge23 : ((q11EdgeS002G016082P00LogY ^ 2) * q11EdgeS002G016082P00LogH3) = N3.frac (159592625680377649031466629642255980591492783434224766409753606000335625) (216059845640453360675847032678922238267809628849637982483905379876350114931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (216059845640453360675847032678922238267809628849637982483905379876350114931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1080299228202266803379235163394611191339048144248189912419526899381750574655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 216059845640453360675847032678922238267809628849637982483905379876350114931 + (159592625680377649031466629642255980591492783434224766409753606000335625 : Int) * 5) * (1080299228202266803379235163394611191339048144248189912419526899381750574655 : Int) = (216857808768855248921004365827133518170767092766809106315954147906351793056 : Int) * 5 * 216059845640453360675847032678922238267809628849637982483905379876350114931 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G016082P00LogY ^ 2) * q11EdgeS002G016082P00LogH3)) = N3.frac (216857808768855248921004365827133518170767092766809106315954147906351793056) (1080299228202266803379235163394611191339048144248189912419526899381750574655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1080299228202266803379235163394611191339048144248189912419526899381750574655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1080299228202266803379235163394611191339048144248189912419526899381750574655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (216857808768855248921004365827133518170767092766809106315954147906351793056 : Int) * 1080299228202266803379235163394611191339048144248189912419526899381750574655 = (216857808768855248921004365827133518170767092766809106315954147906351793056 : Int) * 1080299228202266803379235163394611191339048144248189912419526899381750574655 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G016082P00LogY ^ 2) * q11EdgeS002G016082P00LogH3)) = q11EdgeS002G016082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082P00LogY ^ 2) 2 3 q11EdgeS002G016082P00LogH3 q11EdgeS002G016082P00LogH2 q11EdgeS002G016082P00LogH3_exact hBridge32
theorem q11EdgeS002G016082P00LogH1_exact : hsum (q11EdgeS002G016082P00LogY ^ 2) 1 5 = q11EdgeS002G016082P00LogH1 := by
  have hBridge1 : q11EdgeS002G016082P00LogY = N3.frac (170007220225) (2369030475777) := rfl
  have hInt2 : (2369030475777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2369030475777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5612305395160198983753729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (170007220225 : Int) * (170007220225 : Int) * (5612305395160198983753729 : Int) = (28902454928631649050625 : Int) * 2369030475777 * 2369030475777 := rfl
  have hBridge6 : (q11EdgeS002G016082P00LogY * q11EdgeS002G016082P00LogY) = N3.frac (28902454928631649050625) (5612305395160198983753729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P00LogY ^ 2) = (q11EdgeS002G016082P00LogY * q11EdgeS002G016082P00LogY) := pow_two q11EdgeS002G016082P00LogY
  have hBridge8 : (q11EdgeS002G016082P00LogY ^ 2) = N3.frac (28902454928631649050625) (5612305395160198983753729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P00LogH1 = N3.frac (405451490397238130029066779950969369750159654472568880845428531767694086265223428590192088090101233) (1212593837365396194068525331132592739003480051026409056798015012604866425560152824977700810949827699) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082P00LogH2 = N3.frac (216857808768855248921004365827133518170767092766809106315954147906351793056) (1080299228202266803379235163394611191339048144248189912419526899381750574655) := rfl
  have hInt19 : (5612305395160198983753729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1080299228202266803379235163394611191339048144248189912419526899381750574655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1212593837365396194068525331132592739003480051026409056798015012604866425560152824977700810949827699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28902454928631649050625 : Int) * (216857808768855248921004365827133518170767092766809106315954147906351793056 : Int) * (1212593837365396194068525331132592739003480051026409056798015012604866425560152824977700810949827699 : Int) = (1253544608772732006225002906771790082332970797099195246090194232738611078505820264291817773492000 : Int) * 5612305395160198983753729 * 1080299228202266803379235163394611191339048144248189912419526899381750574655 := rfl
  have hBridge23 : ((q11EdgeS002G016082P00LogY ^ 2) * q11EdgeS002G016082P00LogH2) = N3.frac (1253544608772732006225002906771790082332970797099195246090194232738611078505820264291817773492000) (1212593837365396194068525331132592739003480051026409056798015012604866425560152824977700810949827699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1212593837365396194068525331132592739003480051026409056798015012604866425560152824977700810949827699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1212593837365396194068525331132592739003480051026409056798015012604866425560152824977700810949827699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1212593837365396194068525331132592739003480051026409056798015012604866425560152824977700810949827699 + (1253544608772732006225002906771790082332970797099195246090194232738611078505820264291817773492000 : Int) * 3) * (1212593837365396194068525331132592739003480051026409056798015012604866425560152824977700810949827699 : Int) = (405451490397238130029066779950969369750159654472568880845428531767694086265223428590192088090101233 : Int) * 3 * 1212593837365396194068525331132592739003480051026409056798015012604866425560152824977700810949827699 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G016082P00LogY ^ 2) * q11EdgeS002G016082P00LogH2)) = N3.frac (405451490397238130029066779950969369750159654472568880845428531767694086265223428590192088090101233) (1212593837365396194068525331132592739003480051026409056798015012604866425560152824977700810949827699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1212593837365396194068525331132592739003480051026409056798015012604866425560152824977700810949827699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1212593837365396194068525331132592739003480051026409056798015012604866425560152824977700810949827699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (405451490397238130029066779950969369750159654472568880845428531767694086265223428590192088090101233 : Int) * 1212593837365396194068525331132592739003480051026409056798015012604866425560152824977700810949827699 = (405451490397238130029066779950969369750159654472568880845428531767694086265223428590192088090101233 : Int) * 1212593837365396194068525331132592739003480051026409056798015012604866425560152824977700810949827699 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G016082P00LogY ^ 2) * q11EdgeS002G016082P00LogH2)) = q11EdgeS002G016082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082P00LogY ^ 2) 1 4 q11EdgeS002G016082P00LogH2 q11EdgeS002G016082P00LogH1 q11EdgeS002G016082P00LogH2_exact hBridge32
theorem q11EdgeS002G016082P00LogH0_exact : hsum (q11EdgeS002G016082P00LogY ^ 2) 0 6 = q11EdgeS002G016082P00LogH0 := by
  have hBridge1 : q11EdgeS002G016082P00LogY = N3.frac (170007220225) (2369030475777) := rfl
  have hInt2 : (2369030475777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2369030475777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5612305395160198983753729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (170007220225 : Int) * (170007220225 : Int) * (5612305395160198983753729 : Int) = (28902454928631649050625 : Int) * 2369030475777 * 2369030475777 := rfl
  have hBridge6 : (q11EdgeS002G016082P00LogY * q11EdgeS002G016082P00LogY) = N3.frac (28902454928631649050625) (5612305395160198983753729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P00LogY ^ 2) = (q11EdgeS002G016082P00LogY * q11EdgeS002G016082P00LogY) := pow_two q11EdgeS002G016082P00LogY
  have hBridge8 : (q11EdgeS002G016082P00LogY ^ 2) = N3.frac (28902454928631649050625) (5612305395160198983753729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P00LogH0 = N3.frac (6817165479010774649653054738441432684357636450021819385786134109797352285009189551929388578586135024432559445978717390660196) (6805446935583821946735222725735042787763313138401170767155933932954400356834954436308076069946626165628191220941432798739571) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082P00LogH1 = N3.frac (405451490397238130029066779950969369750159654472568880845428531767694086265223428590192088090101233) (1212593837365396194068525331132592739003480051026409056798015012604866425560152824977700810949827699) := rfl
  have hInt19 : (5612305395160198983753729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1212593837365396194068525331132592739003480051026409056798015012604866425560152824977700810949827699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6805446935583821946735222725735042787763313138401170767155933932954400356834954436308076069946626165628191220941432798739571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28902454928631649050625 : Int) * (405451490397238130029066779950969369750159654472568880845428531767694086265223428590192088090101233 : Int) * (6805446935583821946735222725735042787763313138401170767155933932954400356834954436308076069946626165628191220941432798739571 : Int) = (11718543426952702917832012706389896594323311620648618630200176842951928174235115621312508639508858804368225037284591920625 : Int) * 5612305395160198983753729 * 1212593837365396194068525331132592739003480051026409056798015012604866425560152824977700810949827699 := rfl
  have hBridge23 : ((q11EdgeS002G016082P00LogY ^ 2) * q11EdgeS002G016082P00LogH1) = N3.frac (11718543426952702917832012706389896594323311620648618630200176842951928174235115621312508639508858804368225037284591920625) (6805446935583821946735222725735042787763313138401170767155933932954400356834954436308076069946626165628191220941432798739571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6805446935583821946735222725735042787763313138401170767155933932954400356834954436308076069946626165628191220941432798739571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6805446935583821946735222725735042787763313138401170767155933932954400356834954436308076069946626165628191220941432798739571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6805446935583821946735222725735042787763313138401170767155933932954400356834954436308076069946626165628191220941432798739571 + (11718543426952702917832012706389896594323311620648618630200176842951928174235115621312508639508858804368225037284591920625 : Int) * 1) * (6805446935583821946735222725735042787763313138401170767155933932954400356834954436308076069946626165628191220941432798739571 : Int) = (6817165479010774649653054738441432684357636450021819385786134109797352285009189551929388578586135024432559445978717390660196 : Int) * 1 * 6805446935583821946735222725735042787763313138401170767155933932954400356834954436308076069946626165628191220941432798739571 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G016082P00LogY ^ 2) * q11EdgeS002G016082P00LogH1)) = N3.frac (6817165479010774649653054738441432684357636450021819385786134109797352285009189551929388578586135024432559445978717390660196) (6805446935583821946735222725735042787763313138401170767155933932954400356834954436308076069946626165628191220941432798739571) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6805446935583821946735222725735042787763313138401170767155933932954400356834954436308076069946626165628191220941432798739571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6805446935583821946735222725735042787763313138401170767155933932954400356834954436308076069946626165628191220941432798739571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6817165479010774649653054738441432684357636450021819385786134109797352285009189551929388578586135024432559445978717390660196 : Int) * 6805446935583821946735222725735042787763313138401170767155933932954400356834954436308076069946626165628191220941432798739571 = (6817165479010774649653054738441432684357636450021819385786134109797352285009189551929388578586135024432559445978717390660196 : Int) * 6805446935583821946735222725735042787763313138401170767155933932954400356834954436308076069946626165628191220941432798739571 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G016082P00LogY ^ 2) * q11EdgeS002G016082P00LogH1)) = q11EdgeS002G016082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082P00LogY ^ 2) 0 5 q11EdgeS002G016082P00LogH1 q11EdgeS002G016082P00LogH0 q11EdgeS002G016082P00LogH1_exact hBridge32
theorem q11EdgeS002G016082P00LogP0_exact : (q11EdgeS002G016082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G016082P00LogP0 := by
  have hBridge1 : q11EdgeS002G016082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G016082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G016082P00LogP1_exact : (q11EdgeS002G016082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G016082P00LogP1 := by
  have hBridge1 : q11EdgeS002G016082P00LogP1 = N3.frac (28902454928631649050625) (5612305395160198983753729) := rfl
  have hBridge2 : q11EdgeS002G016082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G016082P00LogY = N3.frac (170007220225) (2369030475777) := rfl
  have hInt4 : (2369030475777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2369030475777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5612305395160198983753729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (170007220225 : Int) * (170007220225 : Int) * (5612305395160198983753729 : Int) = (28902454928631649050625 : Int) * 2369030475777 * 2369030475777 := rfl
  have hBridge8 : (q11EdgeS002G016082P00LogY * q11EdgeS002G016082P00LogY) = N3.frac (28902454928631649050625) (5612305395160198983753729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P00LogY ^ 2) = (q11EdgeS002G016082P00LogY * q11EdgeS002G016082P00LogY) := pow_two q11EdgeS002G016082P00LogY
  have hBridge10 : (q11EdgeS002G016082P00LogY ^ 2) = N3.frac (28902454928631649050625) (5612305395160198983753729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5612305395160198983753729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5612305395160198983753729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (28902454928631649050625 : Int) * (5612305395160198983753729 : Int) = (28902454928631649050625 : Int) * 1 * 5612305395160198983753729 := rfl
  have hBridge15 : (q11EdgeS002G016082P00LogP0 * (q11EdgeS002G016082P00LogY ^ 2)) = N3.frac (28902454928631649050625) (5612305395160198983753729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5612305395160198983753729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5612305395160198983753729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28902454928631649050625 : Int) * 5612305395160198983753729 = (28902454928631649050625 : Int) * 5612305395160198983753729 := rfl
  have hBridge19 : (q11EdgeS002G016082P00LogP0 * (q11EdgeS002G016082P00LogY ^ 2)) = q11EdgeS002G016082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P00LogY ^ 2) 0 q11EdgeS002G016082P00LogP0 q11EdgeS002G016082P00LogP1 q11EdgeS002G016082P00LogP0_exact hBridge19
theorem q11EdgeS002G016082P00LogP2_exact : (q11EdgeS002G016082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G016082P00LogP2 := by
  have hBridge1 : q11EdgeS002G016082P00LogP2 = N3.frac (835351900901583901616405085983155463812890625) (31497971848544277266614804950531637528083321405441) := rfl
  have hBridge2 : q11EdgeS002G016082P00LogP1 = N3.frac (28902454928631649050625) (5612305395160198983753729) := rfl
  have hBridge3 : q11EdgeS002G016082P00LogY = N3.frac (170007220225) (2369030475777) := rfl
  have hInt4 : (2369030475777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2369030475777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5612305395160198983753729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (170007220225 : Int) * (170007220225 : Int) * (5612305395160198983753729 : Int) = (28902454928631649050625 : Int) * 2369030475777 * 2369030475777 := rfl
  have hBridge8 : (q11EdgeS002G016082P00LogY * q11EdgeS002G016082P00LogY) = N3.frac (28902454928631649050625) (5612305395160198983753729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P00LogY ^ 2) = (q11EdgeS002G016082P00LogY * q11EdgeS002G016082P00LogY) := pow_two q11EdgeS002G016082P00LogY
  have hBridge10 : (q11EdgeS002G016082P00LogY ^ 2) = N3.frac (28902454928631649050625) (5612305395160198983753729) := hBridge9.trans hBridge8
  have hInt11 : (5612305395160198983753729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5612305395160198983753729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31497971848544277266614804950531637528083321405441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28902454928631649050625 : Int) * (28902454928631649050625 : Int) * (31497971848544277266614804950531637528083321405441 : Int) = (835351900901583901616405085983155463812890625 : Int) * 5612305395160198983753729 * 5612305395160198983753729 := rfl
  have hBridge15 : (q11EdgeS002G016082P00LogP1 * (q11EdgeS002G016082P00LogY ^ 2)) = N3.frac (835351900901583901616405085983155463812890625) (31497971848544277266614804950531637528083321405441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31497971848544277266614804950531637528083321405441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31497971848544277266614804950531637528083321405441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (835351900901583901616405085983155463812890625 : Int) * 31497971848544277266614804950531637528083321405441 = (835351900901583901616405085983155463812890625 : Int) * 31497971848544277266614804950531637528083321405441 := rfl
  have hBridge19 : (q11EdgeS002G016082P00LogP1 * (q11EdgeS002G016082P00LogY ^ 2)) = q11EdgeS002G016082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P00LogY ^ 2) 1 q11EdgeS002G016082P00LogP1 q11EdgeS002G016082P00LogP2 q11EdgeS002G016082P00LogP1_exact hBridge19
theorem q11EdgeS002G016082P00LogP3_exact : (q11EdgeS002G016082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G016082P00LogP3 := by
  have hBridge1 : q11EdgeS002G016082P00LogP3 = N3.frac (24143720665354800515420808896032901035555687957915443905918212890625) (176776237342189113280238481282754558582753332695158349305013492626104639489) := rfl
  have hBridge2 : q11EdgeS002G016082P00LogP2 = N3.frac (835351900901583901616405085983155463812890625) (31497971848544277266614804950531637528083321405441) := rfl
  have hBridge3 : q11EdgeS002G016082P00LogY = N3.frac (170007220225) (2369030475777) := rfl
  have hInt4 : (2369030475777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2369030475777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5612305395160198983753729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (170007220225 : Int) * (170007220225 : Int) * (5612305395160198983753729 : Int) = (28902454928631649050625 : Int) * 2369030475777 * 2369030475777 := rfl
  have hBridge8 : (q11EdgeS002G016082P00LogY * q11EdgeS002G016082P00LogY) = N3.frac (28902454928631649050625) (5612305395160198983753729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P00LogY ^ 2) = (q11EdgeS002G016082P00LogY * q11EdgeS002G016082P00LogY) := pow_two q11EdgeS002G016082P00LogY
  have hBridge10 : (q11EdgeS002G016082P00LogY ^ 2) = N3.frac (28902454928631649050625) (5612305395160198983753729) := hBridge9.trans hBridge8
  have hInt11 : (31497971848544277266614804950531637528083321405441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5612305395160198983753729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (176776237342189113280238481282754558582753332695158349305013492626104639489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (835351900901583901616405085983155463812890625 : Int) * (28902454928631649050625 : Int) * (176776237342189113280238481282754558582753332695158349305013492626104639489 : Int) = (24143720665354800515420808896032901035555687957915443905918212890625 : Int) * 31497971848544277266614804950531637528083321405441 * 5612305395160198983753729 := rfl
  have hBridge15 : (q11EdgeS002G016082P00LogP2 * (q11EdgeS002G016082P00LogY ^ 2)) = N3.frac (24143720665354800515420808896032901035555687957915443905918212890625) (176776237342189113280238481282754558582753332695158349305013492626104639489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (176776237342189113280238481282754558582753332695158349305013492626104639489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (176776237342189113280238481282754558582753332695158349305013492626104639489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24143720665354800515420808896032901035555687957915443905918212890625 : Int) * 176776237342189113280238481282754558582753332695158349305013492626104639489 = (24143720665354800515420808896032901035555687957915443905918212890625 : Int) * 176776237342189113280238481282754558582753332695158349305013492626104639489 := rfl
  have hBridge19 : (q11EdgeS002G016082P00LogP2 * (q11EdgeS002G016082P00LogY ^ 2)) = q11EdgeS002G016082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P00LogY ^ 2) 2 q11EdgeS002G016082P00LogP2 q11EdgeS002G016082P00LogP3 q11EdgeS002G016082P00LogP2_exact hBridge19
theorem q11EdgeS002G016082P00LogP4_exact : (q11EdgeS002G016082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G016082P00LogP4 := by
  have hBridge1 : q11EdgeS002G016082P00LogP4 = N3.frac (697812798339889651262207651145244174796781532905556807993849455622796337241259918212890625) (992122230571687795146975270926666786457392769021607410107466828494890711821943220436300663504404481) := rfl
  have hBridge2 : q11EdgeS002G016082P00LogP3 = N3.frac (24143720665354800515420808896032901035555687957915443905918212890625) (176776237342189113280238481282754558582753332695158349305013492626104639489) := rfl
  have hBridge3 : q11EdgeS002G016082P00LogY = N3.frac (170007220225) (2369030475777) := rfl
  have hInt4 : (2369030475777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2369030475777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5612305395160198983753729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (170007220225 : Int) * (170007220225 : Int) * (5612305395160198983753729 : Int) = (28902454928631649050625 : Int) * 2369030475777 * 2369030475777 := rfl
  have hBridge8 : (q11EdgeS002G016082P00LogY * q11EdgeS002G016082P00LogY) = N3.frac (28902454928631649050625) (5612305395160198983753729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P00LogY ^ 2) = (q11EdgeS002G016082P00LogY * q11EdgeS002G016082P00LogY) := pow_two q11EdgeS002G016082P00LogY
  have hBridge10 : (q11EdgeS002G016082P00LogY ^ 2) = N3.frac (28902454928631649050625) (5612305395160198983753729) := hBridge9.trans hBridge8
  have hInt11 : (176776237342189113280238481282754558582753332695158349305013492626104639489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5612305395160198983753729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (992122230571687795146975270926666786457392769021607410107466828494890711821943220436300663504404481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24143720665354800515420808896032901035555687957915443905918212890625 : Int) * (28902454928631649050625 : Int) * (992122230571687795146975270926666786457392769021607410107466828494890711821943220436300663504404481 : Int) = (697812798339889651262207651145244174796781532905556807993849455622796337241259918212890625 : Int) * 176776237342189113280238481282754558582753332695158349305013492626104639489 * 5612305395160198983753729 := rfl
  have hBridge15 : (q11EdgeS002G016082P00LogP3 * (q11EdgeS002G016082P00LogY ^ 2)) = N3.frac (697812798339889651262207651145244174796781532905556807993849455622796337241259918212890625) (992122230571687795146975270926666786457392769021607410107466828494890711821943220436300663504404481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (992122230571687795146975270926666786457392769021607410107466828494890711821943220436300663504404481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (992122230571687795146975270926666786457392769021607410107466828494890711821943220436300663504404481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (697812798339889651262207651145244174796781532905556807993849455622796337241259918212890625 : Int) * 992122230571687795146975270926666786457392769021607410107466828494890711821943220436300663504404481 = (697812798339889651262207651145244174796781532905556807993849455622796337241259918212890625 : Int) * 992122230571687795146975270926666786457392769021607410107466828494890711821943220436300663504404481 := rfl
  have hBridge19 : (q11EdgeS002G016082P00LogP3 * (q11EdgeS002G016082P00LogY ^ 2)) = q11EdgeS002G016082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P00LogY ^ 2) 3 q11EdgeS002G016082P00LogP3 q11EdgeS002G016082P00LogP4 q11EdgeS002G016082P00LogP3_exact hBridge19
theorem q11EdgeS002G016082P00LogP5_exact : (q11EdgeS002G016082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G016082P00LogP5 := by
  have hBridge1 : q11EdgeS002G016082P00LogP5 = N3.frac (20168502952640986661684960821289203139406036491259803131351111147911527725922315022607206756574287509918212890625) (5568092947295854320056091321055944099079074385964594264036673217871782110137689993342971329956330499150338271679354108059649) := rfl
  have hBridge2 : q11EdgeS002G016082P00LogP4 = N3.frac (697812798339889651262207651145244174796781532905556807993849455622796337241259918212890625) (992122230571687795146975270926666786457392769021607410107466828494890711821943220436300663504404481) := rfl
  have hBridge3 : q11EdgeS002G016082P00LogY = N3.frac (170007220225) (2369030475777) := rfl
  have hInt4 : (2369030475777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2369030475777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5612305395160198983753729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (170007220225 : Int) * (170007220225 : Int) * (5612305395160198983753729 : Int) = (28902454928631649050625 : Int) * 2369030475777 * 2369030475777 := rfl
  have hBridge8 : (q11EdgeS002G016082P00LogY * q11EdgeS002G016082P00LogY) = N3.frac (28902454928631649050625) (5612305395160198983753729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P00LogY ^ 2) = (q11EdgeS002G016082P00LogY * q11EdgeS002G016082P00LogY) := pow_two q11EdgeS002G016082P00LogY
  have hBridge10 : (q11EdgeS002G016082P00LogY ^ 2) = N3.frac (28902454928631649050625) (5612305395160198983753729) := hBridge9.trans hBridge8
  have hInt11 : (992122230571687795146975270926666786457392769021607410107466828494890711821943220436300663504404481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5612305395160198983753729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5568092947295854320056091321055944099079074385964594264036673217871782110137689993342971329956330499150338271679354108059649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (697812798339889651262207651145244174796781532905556807993849455622796337241259918212890625 : Int) * (28902454928631649050625 : Int) * (5568092947295854320056091321055944099079074385964594264036673217871782110137689993342971329956330499150338271679354108059649 : Int) = (20168502952640986661684960821289203139406036491259803131351111147911527725922315022607206756574287509918212890625 : Int) * 992122230571687795146975270926666786457392769021607410107466828494890711821943220436300663504404481 * 5612305395160198983753729 := rfl
  have hBridge15 : (q11EdgeS002G016082P00LogP4 * (q11EdgeS002G016082P00LogY ^ 2)) = N3.frac (20168502952640986661684960821289203139406036491259803131351111147911527725922315022607206756574287509918212890625) (5568092947295854320056091321055944099079074385964594264036673217871782110137689993342971329956330499150338271679354108059649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5568092947295854320056091321055944099079074385964594264036673217871782110137689993342971329956330499150338271679354108059649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5568092947295854320056091321055944099079074385964594264036673217871782110137689993342971329956330499150338271679354108059649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20168502952640986661684960821289203139406036491259803131351111147911527725922315022607206756574287509918212890625 : Int) * 5568092947295854320056091321055944099079074385964594264036673217871782110137689993342971329956330499150338271679354108059649 = (20168502952640986661684960821289203139406036491259803131351111147911527725922315022607206756574287509918212890625 : Int) * 5568092947295854320056091321055944099079074385964594264036673217871782110137689993342971329956330499150338271679354108059649 := rfl
  have hBridge19 : (q11EdgeS002G016082P00LogP4 * (q11EdgeS002G016082P00LogY ^ 2)) = q11EdgeS002G016082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P00LogY ^ 2) 4 q11EdgeS002G016082P00LogP4 q11EdgeS002G016082P00LogP5 q11EdgeS002G016082P00LogP4_exact hBridge19
theorem q11EdgeS002G016082P00LogP6_exact : (q11EdgeS002G016082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G016082P00LogP6 := by
  have hBridge1 : q11EdgeS002G016082P00LogP6 = N3.frac (582919247566680451297361953234073650155326715831328318418127114453373602960209217609894289816397429999197735220523290693759918212890625) (31249838088861976693187959615036451477469750094060899310106724711478829349234736328751204465439030493034052416153436356801676609888990765650658181121) := rfl
  have hBridge2 : q11EdgeS002G016082P00LogP5 = N3.frac (20168502952640986661684960821289203139406036491259803131351111147911527725922315022607206756574287509918212890625) (5568092947295854320056091321055944099079074385964594264036673217871782110137689993342971329956330499150338271679354108059649) := rfl
  have hBridge3 : q11EdgeS002G016082P00LogY = N3.frac (170007220225) (2369030475777) := rfl
  have hInt4 : (2369030475777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2369030475777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5612305395160198983753729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (170007220225 : Int) * (170007220225 : Int) * (5612305395160198983753729 : Int) = (28902454928631649050625 : Int) * 2369030475777 * 2369030475777 := rfl
  have hBridge8 : (q11EdgeS002G016082P00LogY * q11EdgeS002G016082P00LogY) = N3.frac (28902454928631649050625) (5612305395160198983753729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P00LogY ^ 2) = (q11EdgeS002G016082P00LogY * q11EdgeS002G016082P00LogY) := pow_two q11EdgeS002G016082P00LogY
  have hBridge10 : (q11EdgeS002G016082P00LogY ^ 2) = N3.frac (28902454928631649050625) (5612305395160198983753729) := hBridge9.trans hBridge8
  have hInt11 : (5568092947295854320056091321055944099079074385964594264036673217871782110137689993342971329956330499150338271679354108059649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5612305395160198983753729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31249838088861976693187959615036451477469750094060899310106724711478829349234736328751204465439030493034052416153436356801676609888990765650658181121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20168502952640986661684960821289203139406036491259803131351111147911527725922315022607206756574287509918212890625 : Int) * (28902454928631649050625 : Int) * (31249838088861976693187959615036451477469750094060899310106724711478829349234736328751204465439030493034052416153436356801676609888990765650658181121 : Int) = (582919247566680451297361953234073650155326715831328318418127114453373602960209217609894289816397429999197735220523290693759918212890625 : Int) * 5568092947295854320056091321055944099079074385964594264036673217871782110137689993342971329956330499150338271679354108059649 * 5612305395160198983753729 := rfl
  have hBridge15 : (q11EdgeS002G016082P00LogP5 * (q11EdgeS002G016082P00LogY ^ 2)) = N3.frac (582919247566680451297361953234073650155326715831328318418127114453373602960209217609894289816397429999197735220523290693759918212890625) (31249838088861976693187959615036451477469750094060899310106724711478829349234736328751204465439030493034052416153436356801676609888990765650658181121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31249838088861976693187959615036451477469750094060899310106724711478829349234736328751204465439030493034052416153436356801676609888990765650658181121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31249838088861976693187959615036451477469750094060899310106724711478829349234736328751204465439030493034052416153436356801676609888990765650658181121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (582919247566680451297361953234073650155326715831328318418127114453373602960209217609894289816397429999197735220523290693759918212890625 : Int) * 31249838088861976693187959615036451477469750094060899310106724711478829349234736328751204465439030493034052416153436356801676609888990765650658181121 = (582919247566680451297361953234073650155326715831328318418127114453373602960209217609894289816397429999197735220523290693759918212890625 : Int) * 31249838088861976693187959615036451477469750094060899310106724711478829349234736328751204465439030493034052416153436356801676609888990765650658181121 := rfl
  have hBridge19 : (q11EdgeS002G016082P00LogP5 * (q11EdgeS002G016082P00LogY ^ 2)) = q11EdgeS002G016082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P00LogY ^ 2) 5 q11EdgeS002G016082P00LogP5 q11EdgeS002G016082P00LogP6 q11EdgeS002G016082P00LogP5_exact hBridge19
def q11EdgeS002G016082P00LogPositive : QI := ⟨((841162801999 : Rat) / 549755813888), ((52572675125 : Rat) / 34359738368)⟩
theorem q11EdgeS002G016082P00LogPositive_exact : logPos q11EdgeS002G016082P00LogArgument q11EdgeS002G016082P00LogK = q11EdgeS002G016082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G016082P00LogArgument q11EdgeS002G016082P00LogK q11EdgeS002G016082P00LogDown q11EdgeS002G016082P00LogUp q11EdgeS002G016082P00LogY q11EdgeS002G016082P00LogH0 q11EdgeS002G016082P00LogP6 q11EdgeS002G016082P00LogPositive
    q11EdgeS002G016082P00LogDown_exact q11EdgeS002G016082P00LogUp_exact q11EdgeS002G016082P00LogY_exact q11EdgeS002G016082P00LogH0_exact q11EdgeS002G016082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082P00LogDown = N3.frac (1269518848001) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G016082P00LogUp = N3.frac (634759424001) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G016082P00LogY = N3.frac (170007220225) (2369030475777) := rfl
  have hBridge7 : q11EdgeS002G016082P00LogH0 = N3.frac (6817165479010774649653054738441432684357636450021819385786134109797352285009189551929388578586135024432559445978717390660196) (6805446935583821946735222725735042787763313138401170767155933932954400356834954436308076069946626165628191220941432798739571) := rfl
  have hBridge8 : q11EdgeS002G016082P00LogP6 = N3.frac (582919247566680451297361953234073650155326715831328318418127114453373602960209217609894289816397429999197735220523290693759918212890625) (31249838088861976693187959615036451477469750094060899310106724711478829349234736328751204465439030493034052416153436356801676609888990765650658181121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1269518848001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1269518848000 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G016082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2369030475777 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2369030475776 rfl
  have hInt15 : (0 : Int) * 2369030475777 ≤ (170007220225 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 170007220225 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G016082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2369030475777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6805446935583821946735222725735042787763313138401170767155933932954400356834954436308076069946626165628191220941432798739571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (16122311191681268377738199045792151197536374157932360631609246250335741896598450682111038295333164116154111052230817069050078572046871667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (170007220225 : Int) * (6817165479010774649653054738441432684357636450021819385786134109797352285009189551929388578586135024432559445978717390660196 : Int) * (16122311191681268377738199045792151197536374157932360631609246250335741896598450682111038295333164116154111052230817069050078572046871667 : Int) = (1158967352900452381011414096762192419634101612619346654374517536355702800039464254303628637729292776230291889392907798097005299513664100 : Int) * 2369030475777 * 6805446935583821946735222725735042787763313138401170767155933932954400356834954436308076069946626165628191220941432798739571 := rfl
  have hBridge21 : (q11EdgeS002G016082P00LogY * q11EdgeS002G016082P00LogH0) = N3.frac (1158967352900452381011414096762192419634101612619346654374517536355702800039464254303628637729292776230291889392907798097005299513664100) (16122311191681268377738199045792151197536374157932360631609246250335741896598450682111038295333164116154111052230817069050078572046871667) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (16122311191681268377738199045792151197536374157932360631609246250335741896598450682111038295333164116154111052230817069050078572046871667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (16122311191681268377738199045792151197536374157932360631609246250335741896598450682111038295333164116154111052230817069050078572046871667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1158967352900452381011414096762192419634101612619346654374517536355702800039464254303628637729292776230291889392907798097005299513664100 : Int) * (16122311191681268377738199045792151197536374157932360631609246250335741896598450682111038295333164116154111052230817069050078572046871667 : Int) = (2317934705800904762022828193524384839268203225238693308749035072711405600078928508607257275458585552460583778785815596194010599027328200 : Int) * 1 * 16122311191681268377738199045792151197536374157932360631609246250335741896598450682111038295333164116154111052230817069050078572046871667 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G016082P00LogY * q11EdgeS002G016082P00LogH0)) = N3.frac (2317934705800904762022828193524384839268203225238693308749035072711405600078928508607257275458585552460583778785815596194010599027328200) (16122311191681268377738199045792151197536374157932360631609246250335741896598450682111038295333164116154111052230817069050078572046871667) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2369030475777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (31249838088861976693187959615036451477469750094060899310106724711478829349234736328751204465439030493034052416153436356801676609888990765650658181121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (74031818795610905049947757121697666406867936661458382794634625107881854146480558695756612199020833362098072079702331732587365469156608216703738259794280069206017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (170007220225 : Int) * (582919247566680451297361953234073650155326715831328318418127114453373602960209217609894289816397429999197735220523290693759918212890625 : Int) * (74031818795610905049947757121697666406867936661458382794634625107881854146480558695756612199020833362098072079702331732587365469156608216703738259794280069206017 : Int) = (99100480894459938855913000545001310015826234435162627383589459978918466612658000370280246667786252697997630944956742020715735448896884918212890625 : Int) * 2369030475777 * 31249838088861976693187959615036451477469750094060899310106724711478829349234736328751204465439030493034052416153436356801676609888990765650658181121 := rfl
  have hBridge31 : (q11EdgeS002G016082P00LogY * q11EdgeS002G016082P00LogP6) = N3.frac (99100480894459938855913000545001310015826234435162627383589459978918466612658000370280246667786252697997630944956742020715735448896884918212890625) (74031818795610905049947757121697666406867936661458382794634625107881854146480558695756612199020833362098072079702331732587365469156608216703738259794280069206017) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2369030475777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2369030475777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5612305395160198983753729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (170007220225 : Int) * (170007220225 : Int) * (5612305395160198983753729 : Int) = (28902454928631649050625 : Int) * 2369030475777 * 2369030475777 := rfl
  have hBridge36 : (q11EdgeS002G016082P00LogY * q11EdgeS002G016082P00LogY) = N3.frac (28902454928631649050625) (5612305395160198983753729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G016082P00LogY ^ 2) = (q11EdgeS002G016082P00LogY * q11EdgeS002G016082P00LogY) := pow_two q11EdgeS002G016082P00LogY
  have hBridge38 : (q11EdgeS002G016082P00LogY ^ 2) = N3.frac (28902454928631649050625) (5612305395160198983753729) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5612305395160198983753729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5612305395160198983753729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5612305395160198983753729 - (28902454928631649050625 : Int) * 1) * (5612305395160198983753729 : Int) = (5583402940231567334703104 : Int) * 1 * 5612305395160198983753729 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G016082P00LogY ^ 2)) = N3.frac (5583402940231567334703104) (5612305395160198983753729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (74031818795610905049947757121697666406867936661458382794634625107881854146480558695756612199020833362098072079702331732587365469156608216703738259794280069206017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5612305395160198983753729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (73650567036241225665085211089092243695213822702594141082849950971392879054012843302275018626601637866953739146444196718862957434989218077945979615780902264635392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5583402940231567334703104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (99100480894459938855913000545001310015826234435162627383589459978918466612658000370280246667786252697997630944956742020715735448896884918212890625 : Int) * 5612305395160198983753729 * (73650567036241225665085211089092243695213822702594141082849950971392879054012843302275018626601637866953739146444196718862957434989218077945979615780902264635392 : Int) = (99100480894459938855913000545001310015826234435162627383589459978918466612658000370280246667786252697997630944956742020715735448896884918212890625 : Int) * 74031818795610905049947757121697666406867936661458382794634625107881854146480558695756612199020833362098072079702331732587365469156608216703738259794280069206017 * (5583402940231567334703104 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G016082P00LogY * q11EdgeS002G016082P00LogP6) / ((1 : Rat) - (q11EdgeS002G016082P00LogY ^ 2))) = N3.frac (99100480894459938855913000545001310015826234435162627383589459978918466612658000370280246667786252697997630944956742020715735448896884918212890625) (73650567036241225665085211089092243695213822702594141082849950971392879054012843302275018626601637866953739146444196718862957434989218077945979615780902264635392) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (73650567036241225665085211089092243695213822702594141082849950971392879054012843302275018626601637866953739146444196718862957434989218077945979615780902264635392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (36825283518120612832542605544546121847606911351297070541424975485696439527006421651137509313300818933476869573222098359431478717494609038972989807890451132317696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (99100480894459938855913000545001310015826234435162627383589459978918466612658000370280246667786252697997630944956742020715735448896884918212890625 : Int) * (36825283518120612832542605544546121847606911351297070541424975485696439527006421651137509313300818933476869573222098359431478717494609038972989807890451132317696 : Int) = (99100480894459938855913000545001310015826234435162627383589459978918466612658000370280246667786252697997630944956742020715735448896884918212890625 : Int) * 1 * 73650567036241225665085211089092243695213822702594141082849950971392879054012843302275018626601637866953739146444196718862957434989218077945979615780902264635392 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G016082P00LogY * q11EdgeS002G016082P00LogP6) / ((1 : Rat) - (q11EdgeS002G016082P00LogY ^ 2)))) = N3.frac (99100480894459938855913000545001310015826234435162627383589459978918466612658000370280246667786252697997630944956742020715735448896884918212890625) (36825283518120612832542605544546121847606911351297070541424975485696439527006421651137509313300818933476869573222098359431478717494609038972989807890451132317696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G016082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G016082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G016082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G016082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((634759424001 : Int) * 1099511627776 - (1269518848001 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G016082P00LogUp - q11EdgeS002G016082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1269518848001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1269518848001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1269518848001 : Int) = (1 : Int) * 1099511627776 * (1269518848001 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G016082P00LogUp - q11EdgeS002G016082P00LogDown) / q11EdgeS002G016082P00LogDown) = N3.frac (1) (1269518848001) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (16122311191681268377738199045792151197536374157932360631609246250335741896598450682111038295333164116154111052230817069050078572046871667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (36825283518120612832542605544546121847606911351297070541424975485696439527006421651137509313300818933476869573222098359431478717494609038972989807890451132317696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (405078118699326741157968660990007340323676024864267775955674730342660834797070638162512602446309008268245565305443081953746265892440699428702887886794962455494656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((2317934705800904762022828193524384839268203225238693308749035072711405600078928508607257275458585552460583778785815596194010599027328200 : Int) * 36825283518120612832542605544546121847606911351297070541424975485696439527006421651137509313300818933476869573222098359431478717494609038972989807890451132317696 - (99100480894459938855913000545001310015826234435162627383589459978918466612658000370280246667786252697997630944956742020715735448896884918212890625 : Int) * 16122311191681268377738199045792151197536374157932360631609246250335741896598450682111038295333164116154111052230817069050078572046871667) * (405078118699326741157968660990007340323676024864267775955674730342660834797070638162512602446309008268245565305443081953746265892440699428702887886794962455494656 : Int) = (58238835532349950886203953276074177198373809048304301154049823049558627773066733957251175902176311882617722886263083340517772799554929997511175691125781808500725 : Int) * 16122311191681268377738199045792151197536374157932360631609246250335741896598450682111038295333164116154111052230817069050078572046871667 * 36825283518120612832542605544546121847606911351297070541424975485696439527006421651137509313300818933476869573222098359431478717494609038972989807890451132317696 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G016082P00LogY * q11EdgeS002G016082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G016082P00LogY * q11EdgeS002G016082P00LogP6) / ((1 : Rat) - (q11EdgeS002G016082P00LogY ^ 2))))) = N3.frac (58238835532349950886203953276074177198373809048304301154049823049558627773066733957251175902176311882617722886263083340517772799554929997511175691125781808500725) (405078118699326741157968660990007340323676024864267775955674730342660834797070638162512602446309008268245565305443081953746265892440699428702887886794962455494656) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G016082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (405078118699326741157968660990007340323676024864267775955674730342660834797070638162512602446309008268245565305443081953746265892440699428702887886794962455494656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (193156298970855112627968149657252950822675716812261474588239064380007188223395651894813824866442207464335234310838261582253582903118467058516925757787209728000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((58238835532349950886203953276074177198373809048304301154049823049558627773066733957251175902176311882617722886263083340517772799554929997511175691125781808500725 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 405078118699326741157968660990007340323676024864267775955674730342660834797070638162512602446309008268245565305443081953746265892440699428702887886794962455494656) * (193156298970855112627968149657252950822675716812261474588239064380007188223395651894813824866442207464335234310838261582253582903118467058516925757787209728000000000000000000000 : Int) = (295541928910389105308998731802861896016199174990721926611957226842592072469041835458092516844102968156814925524198939302159698178792439329566637730674659783568597156571324582777 : Int) * 405078118699326741157968660990007340323676024864267775955674730342660834797070638162512602446309008268245565305443081953746265892440699428702887886794962455494656 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G016082P00LogY * q11EdgeS002G016082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G016082P00LogY * q11EdgeS002G016082P00LogP6) / ((1 : Rat) - (q11EdgeS002G016082P00LogY ^ 2))))) + ((q11EdgeS002G016082P00LogK : Rat) * L2.lo)) = N3.frac (295541928910389105308998731802861896016199174990721926611957226842592072469041835458092516844102968156814925524198939302159698178792439329566637730674659783568597156571324582777) (193156298970855112627968149657252950822675716812261474588239064380007188223395651894813824866442207464335234310838261582253582903118467058516925757787209728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (16122311191681268377738199045792151197536374157932360631609246250335741896598450682111038295333164116154111052230817069050078572046871667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (36825283518120612832542605544546121847606911351297070541424975485696439527006421651137509313300818933476869573222098359431478717494609038972989807890451132317696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (405078118699326741157968660990007340323676024864267775955674730342660834797070638162512602446309008268245565305443081953746265892440699428702887886794962455494656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((2317934705800904762022828193524384839268203225238693308749035072711405600078928508607257275458585552460583778785815596194010599027328200 : Int) * 36825283518120612832542605544546121847606911351297070541424975485696439527006421651137509313300818933476869573222098359431478717494609038972989807890451132317696 + (99100480894459938855913000545001310015826234435162627383589459978918466612658000370280246667786252697997630944956742020715735448896884918212890625 : Int) * 16122311191681268377738199045792151197536374157932360631609246250335741896598450682111038295333164116154111052230817069050078572046871667) * (405078118699326741157968660990007340323676024864267775955674730342660834797070638162512602446309008268245565305443081953746265892440699428702887886794962455494656 : Int) = (58238835532352131096783631394729007284385799077124649331207396627361066741186270163516654378184458048044414183822439288398561847879385743691051422593982492094475 : Int) * 16122311191681268377738199045792151197536374157932360631609246250335741896598450682111038295333164116154111052230817069050078572046871667 * 36825283518120612832542605544546121847606911351297070541424975485696439527006421651137509313300818933476869573222098359431478717494609038972989807890451132317696 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G016082P00LogY * q11EdgeS002G016082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G016082P00LogY * q11EdgeS002G016082P00LogP6) / ((1 : Rat) - (q11EdgeS002G016082P00LogY ^ 2))))) = N3.frac (58238835532352131096783631394729007284385799077124649331207396627361066741186270163516654378184458048044414183822439288398561847879385743691051422593982492094475) (405078118699326741157968660990007340323676024864267775955674730342660834797070638162512602446309008268245565305443081953746265892440699428702887886794962455494656) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (405078118699326741157968660990007340323676024864267775955674730342660834797070638162512602446309008268245565305443081953746265892440699428702887886794962455494656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1269518848001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (405078118699326741157968660990007340323676024864267775955674730342660834797070638162512602446309008268245565305443081953746265892440699428702887886794962455494656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((58238835532352131096783631394729007284385799077124649331207396627361066741186270163516654378184458048044414183822439288398561847879385743691051422593982492094475 : Int) * 1269518848001 + (1 : Int) * 405078118699326741157968660990007340323676024864267775955674730342660834797070638162512602446309008268245565305443081953746265892440699428702887886794962455494656) * (405078118699326741157968660990007340323676024864267775955674730342660834797070638162512602446309008268245565305443081953746265892440699428702887886794962455494656 : Int) = (58238835532671211131977411882124161641718044203402872007691826067891271694001693530783002529949154222365840494851044150036988248849297014745666586651513895301131 : Int) * 405078118699326741157968660990007340323676024864267775955674730342660834797070638162512602446309008268245565305443081953746265892440699428702887886794962455494656 * 1269518848001 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G016082P00LogY * q11EdgeS002G016082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G016082P00LogY * q11EdgeS002G016082P00LogP6) / ((1 : Rat) - (q11EdgeS002G016082P00LogY ^ 2))))) + ((q11EdgeS002G016082P00LogUp - q11EdgeS002G016082P00LogDown) / q11EdgeS002G016082P00LogDown)) = N3.frac (58238835532671211131977411882124161641718044203402872007691826067891271694001693530783002529949154222365840494851044150036988248849297014745666586651513895301131) (405078118699326741157968660990007340323676024864267775955674730342660834797070638162512602446309008268245565305443081953746265892440699428702887886794962455494656) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G016082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (405078118699326741157968660990007340323676024864267775955674730342660834797070638162512602446309008268245565305443081953746265892440699428702887886794962455494656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (193156298970855112627968149657252950822675716812261474588239064380007188223395651894813824866442207464335234310838261582253582903118467058516925757787209728000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((58238835532671211131977411882124161641718044203402872007691826067891271694001693530783002529949154222365840494851044150036988248849297014745666586651513895301131 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 405078118699326741157968660990007340323676024864267775955674730342660834797070638162512602446309008268245565305443081953746265892440699428702887886794962455494656) * (193156298970855112627968149657252950822675716812261474588239064380007188223395651894813824866442207464335234310838261582253582903118467058516925757787209728000000000000000000000 : Int) = (295541928910542294132023297901765856208717491487131622015194262149551787107201734709180253115659337755238474610521999731759320228078925564776094855056017684978610248504379470983 : Int) * 405078118699326741157968660990007340323676024864267775955674730342660834797070638162512602446309008268245565305443081953746265892440699428702887886794962455494656 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G016082P00LogY * q11EdgeS002G016082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G016082P00LogY * q11EdgeS002G016082P00LogP6) / ((1 : Rat) - (q11EdgeS002G016082P00LogY ^ 2))))) + ((q11EdgeS002G016082P00LogUp - q11EdgeS002G016082P00LogDown) / q11EdgeS002G016082P00LogDown)) + ((q11EdgeS002G016082P00LogK : Rat) * L2.hi)) = N3.frac (295541928910542294132023297901765856208717491487131622015194262149551787107201734709180253115659337755238474610521999731759320228078925564776094855056017684978610248504379470983) (193156298970855112627968149657252950822675716812261474588239064380007188223395651894813824866442207464335234310838261582253582903118467058516925757787209728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (193156298970855112627968149657252950822675716812261474588239064380007188223395651894813824866442207464335234310838261582253582903118467058516925757787209728000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1682325603998 : Int) * 193156298970855112627968149657252950822675716812261474588239064380007188223395651894813824866442207464335234310838261582253582903118467058516925757787209728000000000000000000000 ≤ (295541928910389105308998731802861896016199174990721926611957226842592072469041835458092516844102968156814925524198939302159698178792439329566637730674659783568597156571324582777 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 158706065440644625639815249871088278001546817522490860671290204083781243100436745066374590854476085150354136517153241380596237326182440341902407689810825234542227053583324413952 rfl
  have hInt114 : (295541928910389105308998731802861896016199174990721926611957226842592072469041835458092516844102968156814925524198939302159698178792439329566637730674659783568597156571324582777 : Int) * 1099511627776 < ((1682325603998 : Int)+1) * 193156298970855112627968149657252950822675716812261474588239064380007188223395651894813824866442207464335234310838261582253582903118467058516925757787209728000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34450233530210486988152899786164672821128899289770613916948860296225945122958906828439234011966122313981097793685020201657345576936026716614518067976384493457772946416675586047 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G016082P00LogY * q11EdgeS002G016082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G016082P00LogY * q11EdgeS002G016082P00LogP6) / ((1 : Rat) - (q11EdgeS002G016082P00LogY ^ 2))))) + ((q11EdgeS002G016082P00LogK : Rat) * L2.lo))) = N3.frac (1682325603998) 1099511627776 := root129_rdn_cert (1682325603998 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (193156298970855112627968149657252950822675716812261474588239064380007188223395651894813824866442207464335234310838261582253582903118467058516925757787209728000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1682325604000 : Int)-1) * 193156298970855112627968149657252950822675716812261474588239064380007188223395651894813824866442207464335234310838261582253582903118467058516925757787209728000000000000000000000 < (295541928910542294132023297901765856208717491487131622015194262149551787107201734709180253115659337755238474610521999731759320228078925564776094855056017684978610248504379470983 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133982658630619772053846580982355834841448553311726776006710803163419725808681339701501872091789777080124613761409271163708034257632180421212405100586435803326141605316088823807 rfl
  have hInt118 : (295541928910542294132023297901765856208717491487131622015194262149551787107201734709180253115659337755238474610521999731759320228078925564776094855056017684978610248504379470983 : Int) * 1099511627776 ≤ (1682325604000 : Int) * 193156298970855112627968149657252950822675716812261474588239064380007188223395651894813824866442207464335234310838261582253582903118467058516925757787209728000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59173640340235340574121568674897115981227163500534698581528261216587462414714312193311952774652430384210620549428990418545548645486286637304520657200773924673858394683911176192 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G016082P00LogY * q11EdgeS002G016082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G016082P00LogY * q11EdgeS002G016082P00LogP6) / ((1 : Rat) - (q11EdgeS002G016082P00LogY ^ 2))))) + ((q11EdgeS002G016082P00LogUp - q11EdgeS002G016082P00LogDown) / q11EdgeS002G016082P00LogDown)) + ((q11EdgeS002G016082P00LogK : Rat) * L2.hi))) = N3.frac (1682325604000) 1099511627776 := root129_rup_cert (1682325604000 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G016082P00LogPositive.lo = N3.frac (841162801999) (549755813888) := rfl
  have hBridge121 : q11EdgeS002G016082P00LogPositive.hi = N3.frac (52572675125) (34359738368) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1682325603998 : Int) * 549755813888 = (841162801999 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G016082P00LogY * q11EdgeS002G016082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G016082P00LogY * q11EdgeS002G016082P00LogP6) / ((1 : Rat) - (q11EdgeS002G016082P00LogY ^ 2))))) + ((q11EdgeS002G016082P00LogK : Rat) * L2.lo))) = q11EdgeS002G016082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1682325604000 : Int) * 34359738368 = (52572675125 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G016082P00LogY * q11EdgeS002G016082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G016082P00LogY * q11EdgeS002G016082P00LogP6) / ((1 : Rat) - (q11EdgeS002G016082P00LogY ^ 2))))) + ((q11EdgeS002G016082P00LogUp - q11EdgeS002G016082P00LogDown) / q11EdgeS002G016082P00LogDown)) + ((q11EdgeS002G016082P00LogK : Rat) * L2.hi))) = q11EdgeS002G016082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G016082P00LogValue : QI := ⟨((841162801999 : Rat) / 549755813888), ((52572675125 : Rat) / 34359738368)⟩
theorem q11EdgeS002G016082P00LogValue_exact : logI q11EdgeS002G016082P00LogArgument = q11EdgeS002G016082P00LogValue := by
  refine q11LogI082_exact q11EdgeS002G016082P00LogArgument q11EdgeS002G016082P00LogK q11EdgeS002G016082P00LogPositive q11EdgeS002G016082P00LogValue q11EdgeS002G016082P00LogK_exact q11EdgeS002G016082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082P00LogArgument = N3.frac (28499812052639107041836385737523628474081) (6170817154591059718602667603752025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6170817154591059718602667603752025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6170817154591059718602667603752024999999 rfl
  have hInt7 : (0 : Int) * 6170817154591059718602667603752025000000 < (28499812052639107041836385737523628474081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28499812052639107041836385737523628474080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G016082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G016082P00LogPositive.lo = N3.frac (841162801999) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G016082P00LogPositive.hi = N3.frac (52572675125) (34359738368) := rfl
  have hBridge11 : q11EdgeS002G016082P00LogValue.lo = N3.frac (841162801999) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G016082P00LogValue.hi = N3.frac (52572675125) (34359738368) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (841162801999 : Int) * 549755813888 = (841162801999 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G016082P00LogPositive.lo = q11EdgeS002G016082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (52572675125 : Int) * 34359738368 = (52572675125 : Int) * 34359738368 := rfl
  have hBridge20 : q11EdgeS002G016082P00LogPositive.hi = q11EdgeS002G016082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G016082P00AtanMagnitude : Rat := ((168296844525867806991 : Rat) / 13265902731250000000)
def q11EdgeS002G016082P00AtanReduced : Rat := ((13265902731250000000 : Rat) / 168296844525867806991)
def q11EdgeS002G016082P00AtanRatio : Rat := ((13265902731250000000 : Rat) / 168296844525867806991)
def q11EdgeS002G016082P00AtanDown : Rat := ((86668376623 : Rat) / 1099511627776)
def q11EdgeS002G016082P00AtanUp : Rat := ((5416773539 : Rat) / 68719476736)
def q11EdgeS002G016082P00AtanIndex : Nat := 0
theorem q11EdgeS002G016082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G016082P00AtanArgument = q11EdgeS002G016082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G016082P00AtanArgument = N3.frac (168296844525867806991) (13265902731250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13265902731250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13265902731249999999 rfl
  have hInt5 : (0 : Int) * 13265902731250000000 ≤ (168296844525867806991 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168296844525867806991 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G016082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G016082P00AtanMagnitude = N3.frac (168296844525867806991) (13265902731250000000) := rfl
  have hInt8 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (168296844525867806991 : Int) * 13265902731250000000 = (168296844525867806991 : Int) * 13265902731250000000 := rfl
  have hBridge11 : q11EdgeS002G016082P00AtanArgument = q11EdgeS002G016082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G016082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G016082P00AtanMagnitude = q11EdgeS002G016082P00AtanReduced := by
  have hBridge1 : q11EdgeS002G016082P00AtanMagnitude = N3.frac (168296844525867806991) (13265902731250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13265902731250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13265902731249999999 rfl
  have hInt5 : (1 : Int) * 13265902731250000000 < (168296844525867806991 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 155030941794617806990 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G016082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (168296844525867806991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (168296844525867806991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 13265902731250000000 * (168296844525867806991 : Int) = (13265902731250000000 : Int) * 1 * (168296844525867806991 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G016082P00AtanMagnitude) = N3.frac (13265902731250000000) (168296844525867806991) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G016082P00AtanReduced = N3.frac (13265902731250000000) (168296844525867806991) := rfl
  have hInt14 : (168296844525867806991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (168296844525867806991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (13265902731250000000 : Int) * 168296844525867806991 = (13265902731250000000 : Int) * 168296844525867806991 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G016082P00AtanMagnitude) = q11EdgeS002G016082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G016082P00AtanIndex_exact : atIdx q11EdgeS002G016082P00AtanReduced = q11EdgeS002G016082P00AtanIndex := by
  have hBridge1 : q11EdgeS002G016082P00AtanReduced = N3.frac (13265902731250000000) (168296844525867806991) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (168296844525867806991 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 168296844525867806990 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (13265902731250000000 : Int) * 8 < (1 : Int) * 168296844525867806991 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62169622675867806990 rfl
  have hBridge13 : q11EdgeS002G016082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G016082P00AtanIndex]
theorem q11EdgeS002G016082P00AtanRatio_exact : (q11EdgeS002G016082P00AtanReduced - (q11EdgeS002G016082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G016082P00AtanReduced * ((q11EdgeS002G016082P00AtanIndex : Rat) / 4)) = q11EdgeS002G016082P00AtanRatio := by
  have hBridge1 : q11EdgeS002G016082P00AtanReduced = N3.frac (13265902731250000000) (168296844525867806991) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G016082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G016082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G016082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G016082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (168296844525867806991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (168296844525867806991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((13265902731250000000 : Int) * 1 - (0 : Int) * 168296844525867806991) * (168296844525867806991 : Int) = (13265902731250000000 : Int) * 168296844525867806991 * 1 := rfl
  have hBridge16 : (q11EdgeS002G016082P00AtanReduced - ((q11EdgeS002G016082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (13265902731250000000) (168296844525867806991) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (168296844525867806991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13265902731250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 168296844525867806991 * 1 := rfl
  have hBridge22 : (q11EdgeS002G016082P00AtanReduced * ((q11EdgeS002G016082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G016082P00AtanReduced * ((q11EdgeS002G016082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (168296844525867806991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (168296844525867806991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (13265902731250000000 : Int) * 1 * (168296844525867806991 : Int) = (13265902731250000000 : Int) * 168296844525867806991 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G016082P00AtanReduced - ((q11EdgeS002G016082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G016082P00AtanReduced * ((q11EdgeS002G016082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (13265902731250000000) (168296844525867806991) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G016082P00AtanRatio = N3.frac (13265902731250000000) (168296844525867806991) := rfl
  have hInt35 : (168296844525867806991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (168296844525867806991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (13265902731250000000 : Int) * 168296844525867806991 = (13265902731250000000 : Int) * 168296844525867806991 := rfl
  have hBridge38 : ((q11EdgeS002G016082P00AtanReduced - ((q11EdgeS002G016082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G016082P00AtanReduced * ((q11EdgeS002G016082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G016082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G016082P00AtanDown_exact : rdn q11EdgeS002G016082P00AtanRatio = q11EdgeS002G016082P00AtanDown := by
  have hBridge1 : q11EdgeS002G016082P00AtanRatio = N3.frac (13265902731250000000) (168296844525867806991) := rfl
  have hInt2 : 0 < (168296844525867806991 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (86668376623 : Int) * 168296844525867806991 ≤ (13265902731250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124384800992939628607 rfl
  have hInt4 : (13265902731250000000 : Int) * 1099511627776 < ((86668376623 : Int)+1) * 168296844525867806991 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43912043532928178383 rfl
  have hBridge5 : (rdn q11EdgeS002G016082P00AtanRatio) = N3.frac (86668376623) 1099511627776 := root129_rdn_cert (86668376623 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G016082P00AtanDown = N3.frac (86668376623) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (86668376623 : Int) * 1099511627776 = (86668376623 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G016082P00AtanRatio) = q11EdgeS002G016082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G016082P00AtanUp_exact : rup q11EdgeS002G016082P00AtanRatio = q11EdgeS002G016082P00AtanUp := by
  have hBridge1 : q11EdgeS002G016082P00AtanRatio = N3.frac (13265902731250000000) (168296844525867806991) := rfl
  have hInt2 : 0 < (168296844525867806991 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((86668376624 : Int)-1) * 168296844525867806991 < (13265902731250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 124384800992939628606 rfl
  have hInt4 : (13265902731250000000 : Int) * 1099511627776 ≤ (86668376624 : Int) * 168296844525867806991 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43912043532928178384 rfl
  have hBridge5 : (rup q11EdgeS002G016082P00AtanRatio) = N3.frac (86668376624) 1099511627776 := root129_rup_cert (86668376624 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G016082P00AtanUp = N3.frac (5416773539) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (86668376624 : Int) * 68719476736 = (5416773539 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G016082P00AtanRatio) = q11EdgeS002G016082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G016082P00AtanH0 : Rat := ((8929033475269967031767549193695170368264343134266288355077407748758613072741290156472939439445187309020942045603641912484453 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G016082P00AtanH1 : Rat := ((2457908492553222567673595581895743489142492428002852064756195937409685653353457800309450356036259003 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G016082P00AtanH2 : Rat := ((1219017065383046040197410159175457157151887251579546249324853969527827429413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G016082P00AtanH3 : Rat := ((143993000079382779877847379757276772087071818924799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G016082P00AtanH4 : Rat := ((13230581348202725365810775 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G016082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G016082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G016082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G016082P00AtanP1 : Rat := ((7511407506466172884129 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G016082P00AtanP2 : Rat := ((56421242728196369038097794902445150060088641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G016082P00AtanP3 : Rat := ((423802946152724177683459446377030724444274138830479065428362078689 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G016082P00AtanP4 : Rat := ((3183356630994051652309597691983961237719128477886380049672996200091813284692944777226881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G016082P00AtanP5 : Rat := ((23911488893807586364391688190408965552716356962771776824450988088602591117718758478432158843346768514357071649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G016082P00AtanP6 : Rat := ((179608937167728828878679812141318187892727298766868481719747206142102334016949306926545928442675086309652992529688362028761027958721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G016082P00AtanH6_exact : hsum (-q11EdgeS002G016082P00AtanDown ^ 2) 6 0 = q11EdgeS002G016082P00AtanH6 := by
  have hBridge1 : q11EdgeS002G016082P00AtanDown = N3.frac (86668376623) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86668376623 : Int) * (86668376623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7511407506466172884129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G016082P00AtanDown * q11EdgeS002G016082P00AtanDown) = N3.frac (7511407506466172884129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P00AtanDown ^ 2) = (q11EdgeS002G016082P00AtanDown * q11EdgeS002G016082P00AtanDown) := pow_two q11EdgeS002G016082P00AtanDown
  have hBridge8 : (q11EdgeS002G016082P00AtanDown ^ 2) = N3.frac (7511407506466172884129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082P00AtanDown ^ 2)) = N3.frac (-7511407506466172884129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7511407506466172884129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G016082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G016082P00AtanH5_exact : hsum (-q11EdgeS002G016082P00AtanDown ^ 2) 5 1 = q11EdgeS002G016082P00AtanH5 := by
  have hBridge1 : q11EdgeS002G016082P00AtanDown = N3.frac (86668376623) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86668376623 : Int) * (86668376623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7511407506466172884129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G016082P00AtanDown * q11EdgeS002G016082P00AtanDown) = N3.frac (7511407506466172884129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P00AtanDown ^ 2) = (q11EdgeS002G016082P00AtanDown * q11EdgeS002G016082P00AtanDown) := pow_two q11EdgeS002G016082P00AtanDown
  have hBridge8 : (q11EdgeS002G016082P00AtanDown ^ 2) = N3.frac (7511407506466172884129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082P00AtanDown ^ 2)) = N3.frac (-7511407506466172884129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7511407506466172884129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7511407506466172884129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G016082P00AtanDown ^ 2)) * q11EdgeS002G016082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G016082P00AtanDown ^ 2)) * q11EdgeS002G016082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G016082P00AtanDown ^ 2)) * q11EdgeS002G016082P00AtanH6)) = q11EdgeS002G016082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082P00AtanDown ^ 2) 5 0 q11EdgeS002G016082P00AtanH6 q11EdgeS002G016082P00AtanH5 q11EdgeS002G016082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e66d9ff5bb377c05 : q11EdgeS002G016082P00AtanH4 = N3.frac (13230581348202725365810775) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G016082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P00AtanH4_exact : hsum (-q11EdgeS002G016082P00AtanDown ^ 2) 4 2 = q11EdgeS002G016082P00AtanH4 := by
  have hBridge1 : q11EdgeS002G016082P00AtanDown = N3.frac (86668376623) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86668376623 : Int) * (86668376623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7511407506466172884129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G016082P00AtanDown * q11EdgeS002G016082P00AtanDown) = N3.frac (7511407506466172884129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P00AtanDown ^ 2) = (q11EdgeS002G016082P00AtanDown * q11EdgeS002G016082P00AtanDown) := pow_two q11EdgeS002G016082P00AtanDown
  have hBridge8 : (q11EdgeS002G016082P00AtanDown ^ 2) = N3.frac (7511407506466172884129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082P00AtanDown ^ 2)) = N3.frac (-7511407506466172884129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7511407506466172884129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082P00AtanH4 = N3.frac (13230581348202725365810775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e66d9ff5bb377c05
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7511407506466172884129 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7511407506466172884129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G016082P00AtanDown ^ 2)) * q11EdgeS002G016082P00AtanH5) = N3.frac (-7511407506466172884129) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7511407506466172884129 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13230581348202725365810775 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G016082P00AtanDown ^ 2)) * q11EdgeS002G016082P00AtanH5)) = N3.frac (13230581348202725365810775) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13230581348202725365810775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13230581348202725365810775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G016082P00AtanDown ^ 2)) * q11EdgeS002G016082P00AtanH5)) = q11EdgeS002G016082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082P00AtanDown ^ 2) 4 1 q11EdgeS002G016082P00AtanH5 q11EdgeS002G016082P00AtanH4 q11EdgeS002G016082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_944ee9398c1198e2 : q11EdgeS002G016082P00AtanH3 = N3.frac (143993000079382779877847379757276772087071818924799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G016082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P00AtanH3_exact : hsum (-q11EdgeS002G016082P00AtanDown ^ 2) 3 3 = q11EdgeS002G016082P00AtanH3 := by
  have hBridge1 : q11EdgeS002G016082P00AtanDown = N3.frac (86668376623) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86668376623 : Int) * (86668376623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7511407506466172884129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G016082P00AtanDown * q11EdgeS002G016082P00AtanDown) = N3.frac (7511407506466172884129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P00AtanDown ^ 2) = (q11EdgeS002G016082P00AtanDown * q11EdgeS002G016082P00AtanDown) := pow_two q11EdgeS002G016082P00AtanDown
  have hBridge8 : (q11EdgeS002G016082P00AtanDown ^ 2) = N3.frac (7511407506466172884129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082P00AtanDown ^ 2)) = N3.frac (-7511407506466172884129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7511407506466172884129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082P00AtanH3 = N3.frac (143993000079382779877847379757276772087071818924799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_944ee9398c1198e2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082P00AtanH4 = N3.frac (13230581348202725365810775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e66d9ff5bb377c05
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-7511407506466172884129 : Int) * (13230581348202725365810775 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-99380288053801289188202668805035265552214689975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082P00AtanDown ^ 2)) * q11EdgeS002G016082P00AtanH4) = N3.frac (-99380288053801289188202668805035265552214689975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-99380288053801289188202668805035265552214689975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143993000079382779877847379757276772087071818924799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G016082P00AtanDown ^ 2)) * q11EdgeS002G016082P00AtanH4)) = N3.frac (143993000079382779877847379757276772087071818924799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143993000079382779877847379757276772087071818924799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143993000079382779877847379757276772087071818924799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G016082P00AtanDown ^ 2)) * q11EdgeS002G016082P00AtanH4)) = q11EdgeS002G016082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082P00AtanDown ^ 2) 3 2 q11EdgeS002G016082P00AtanH4 q11EdgeS002G016082P00AtanH3 q11EdgeS002G016082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d254caa0ed863a6e : q11EdgeS002G016082P00AtanH2 = N3.frac (1219017065383046040197410159175457157151887251579546249324853969527827429413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G016082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P00AtanH2_exact : hsum (-q11EdgeS002G016082P00AtanDown ^ 2) 2 4 = q11EdgeS002G016082P00AtanH2 := by
  have hBridge1 : q11EdgeS002G016082P00AtanDown = N3.frac (86668376623) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86668376623 : Int) * (86668376623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7511407506466172884129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G016082P00AtanDown * q11EdgeS002G016082P00AtanDown) = N3.frac (7511407506466172884129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P00AtanDown ^ 2) = (q11EdgeS002G016082P00AtanDown * q11EdgeS002G016082P00AtanDown) := pow_two q11EdgeS002G016082P00AtanDown
  have hBridge8 : (q11EdgeS002G016082P00AtanDown ^ 2) = N3.frac (7511407506466172884129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082P00AtanDown ^ 2)) = N3.frac (-7511407506466172884129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7511407506466172884129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082P00AtanH2 = N3.frac (1219017065383046040197410159175457157151887251579546249324853969527827429413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d254caa0ed863a6e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082P00AtanH3 = N3.frac (143993000079382779877847379757276772087071818924799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_944ee9398c1198e2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7511407506466172884129 : Int) * (143993000079382779877847379757276772087071818924799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1081590101674860040763001767877074863311817791051537730683825593591615071 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082P00AtanDown ^ 2)) * q11EdgeS002G016082P00AtanH3) = N3.frac (-1081590101674860040763001767877074863311817791051537730683825593591615071) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1081590101674860040763001767877074863311817791051537730683825593591615071 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1219017065383046040197410159175457157151887251579546249324853969527827429413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G016082P00AtanDown ^ 2)) * q11EdgeS002G016082P00AtanH3)) = N3.frac (1219017065383046040197410159175457157151887251579546249324853969527827429413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1219017065383046040197410159175457157151887251579546249324853969527827429413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1219017065383046040197410159175457157151887251579546249324853969527827429413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G016082P00AtanDown ^ 2)) * q11EdgeS002G016082P00AtanH3)) = q11EdgeS002G016082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082P00AtanDown ^ 2) 2 3 q11EdgeS002G016082P00AtanH3 q11EdgeS002G016082P00AtanH2 q11EdgeS002G016082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e195e2cb5039f6a2 : q11EdgeS002G016082P00AtanH1 = N3.frac (2457908492553222567673595581895743489142492428002852064756195937409685653353457800309450356036259003) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G016082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P00AtanH1_exact : hsum (-q11EdgeS002G016082P00AtanDown ^ 2) 1 5 = q11EdgeS002G016082P00AtanH1 := by
  have hBridge1 : q11EdgeS002G016082P00AtanDown = N3.frac (86668376623) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86668376623 : Int) * (86668376623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7511407506466172884129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G016082P00AtanDown * q11EdgeS002G016082P00AtanDown) = N3.frac (7511407506466172884129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P00AtanDown ^ 2) = (q11EdgeS002G016082P00AtanDown * q11EdgeS002G016082P00AtanDown) := pow_two q11EdgeS002G016082P00AtanDown
  have hBridge8 : (q11EdgeS002G016082P00AtanDown ^ 2) = N3.frac (7511407506466172884129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082P00AtanDown ^ 2)) = N3.frac (-7511407506466172884129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7511407506466172884129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082P00AtanH1 = N3.frac (2457908492553222567673595581895743489142492428002852064756195937409685653353457800309450356036259003) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e195e2cb5039f6a2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082P00AtanH2 = N3.frac (1219017065383046040197410159175457157151887251579546249324853969527827429413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d254caa0ed863a6e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7511407506466172884129 : Int) * (1219017065383046040197410159175457157151887251579546249324853969527827429413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-9156533935428577492654488730089203223631295319081884532637119624978129923182034967070854375486277 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082P00AtanDown ^ 2)) * q11EdgeS002G016082P00AtanH2) = N3.frac (-9156533935428577492654488730089203223631295319081884532637119624978129923182034967070854375486277) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-9156533935428577492654488730089203223631295319081884532637119624978129923182034967070854375486277 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2457908492553222567673595581895743489142492428002852064756195937409685653353457800309450356036259003 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G016082P00AtanDown ^ 2)) * q11EdgeS002G016082P00AtanH2)) = N3.frac (2457908492553222567673595581895743489142492428002852064756195937409685653353457800309450356036259003) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2457908492553222567673595581895743489142492428002852064756195937409685653353457800309450356036259003 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2457908492553222567673595581895743489142492428002852064756195937409685653353457800309450356036259003 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G016082P00AtanDown ^ 2)) * q11EdgeS002G016082P00AtanH2)) = q11EdgeS002G016082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082P00AtanDown ^ 2) 1 4 q11EdgeS002G016082P00AtanH2 q11EdgeS002G016082P00AtanH1 q11EdgeS002G016082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cc47d342578c4ec6 : q11EdgeS002G016082P00AtanH0 = N3.frac (8929033475269967031767549193695170368264343134266288355077407748758613072741290156472939439445187309020942045603641912484453) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G016082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P00AtanH0_exact : hsum (-q11EdgeS002G016082P00AtanDown ^ 2) 0 6 = q11EdgeS002G016082P00AtanH0 := by
  have hBridge1 : q11EdgeS002G016082P00AtanDown = N3.frac (86668376623) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86668376623 : Int) * (86668376623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7511407506466172884129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G016082P00AtanDown * q11EdgeS002G016082P00AtanDown) = N3.frac (7511407506466172884129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P00AtanDown ^ 2) = (q11EdgeS002G016082P00AtanDown * q11EdgeS002G016082P00AtanDown) := pow_two q11EdgeS002G016082P00AtanDown
  have hBridge8 : (q11EdgeS002G016082P00AtanDown ^ 2) = N3.frac (7511407506466172884129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082P00AtanDown ^ 2)) = N3.frac (-7511407506466172884129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7511407506466172884129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082P00AtanH0 = N3.frac (8929033475269967031767549193695170368264343134266288355077407748758613072741290156472939439445187309020942045603641912484453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cc47d342578c4ec6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082P00AtanH1 = N3.frac (2457908492553222567673595581895743489142492428002852064756195937409685653353457800309450356036259003) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e195e2cb5039f6a2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7511407506466172884129 : Int) * (2457908492553222567673595581895743489142492428002852064756195937409685653353457800309450356036259003 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-18462352301171231390210737295265776288087437886971116880826921654730937547064582918781709670490276904462445281928152063387 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082P00AtanDown ^ 2)) * q11EdgeS002G016082P00AtanH1) = N3.frac (-18462352301171231390210737295265776288087437886971116880826921654730937547064582918781709670490276904462445281928152063387) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-18462352301171231390210737295265776288087437886971116880826921654730937547064582918781709670490276904462445281928152063387 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8929033475269967031767549193695170368264343134266288355077407748758613072741290156472939439445187309020942045603641912484453 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G016082P00AtanDown ^ 2)) * q11EdgeS002G016082P00AtanH1)) = N3.frac (8929033475269967031767549193695170368264343134266288355077407748758613072741290156472939439445187309020942045603641912484453) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8929033475269967031767549193695170368264343134266288355077407748758613072741290156472939439445187309020942045603641912484453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8929033475269967031767549193695170368264343134266288355077407748758613072741290156472939439445187309020942045603641912484453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G016082P00AtanDown ^ 2)) * q11EdgeS002G016082P00AtanH1)) = q11EdgeS002G016082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082P00AtanDown ^ 2) 0 5 q11EdgeS002G016082P00AtanH1 q11EdgeS002G016082P00AtanH0 q11EdgeS002G016082P00AtanH1_exact hBridge33
theorem q11EdgeS002G016082P00AtanP0_exact : (q11EdgeS002G016082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G016082P00AtanP0 := by
  have hBridge1 : q11EdgeS002G016082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G016082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_06d2fa6785d1099f : q11EdgeS002G016082P00AtanP1 = N3.frac (7511407506466172884129) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G016082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P00AtanP1_exact : (q11EdgeS002G016082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G016082P00AtanP1 := by
  have hBridge1 : q11EdgeS002G016082P00AtanP1 = N3.frac (7511407506466172884129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_06d2fa6785d1099f
  have hBridge2 : q11EdgeS002G016082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G016082P00AtanDown = N3.frac (86668376623) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86668376623 : Int) * (86668376623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7511407506466172884129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G016082P00AtanDown * q11EdgeS002G016082P00AtanDown) = N3.frac (7511407506466172884129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P00AtanDown ^ 2) = (q11EdgeS002G016082P00AtanDown * q11EdgeS002G016082P00AtanDown) := pow_two q11EdgeS002G016082P00AtanDown
  have hBridge10 : (q11EdgeS002G016082P00AtanDown ^ 2) = N3.frac (7511407506466172884129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7511407506466172884129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7511407506466172884129 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P00AtanP0 * (q11EdgeS002G016082P00AtanDown ^ 2)) = N3.frac (7511407506466172884129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7511407506466172884129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7511407506466172884129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082P00AtanP0 * (q11EdgeS002G016082P00AtanDown ^ 2)) = q11EdgeS002G016082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P00AtanDown ^ 2) 0 q11EdgeS002G016082P00AtanP0 q11EdgeS002G016082P00AtanP1 q11EdgeS002G016082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fb7480ed9e0d43f6 : q11EdgeS002G016082P00AtanP2 = N3.frac (56421242728196369038097794902445150060088641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G016082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P00AtanP2_exact : (q11EdgeS002G016082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G016082P00AtanP2 := by
  have hBridge1 : q11EdgeS002G016082P00AtanP2 = N3.frac (56421242728196369038097794902445150060088641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fb7480ed9e0d43f6
  have hBridge2 : q11EdgeS002G016082P00AtanP1 = N3.frac (7511407506466172884129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_06d2fa6785d1099f
  have hBridge3 : q11EdgeS002G016082P00AtanDown = N3.frac (86668376623) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86668376623 : Int) * (86668376623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7511407506466172884129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G016082P00AtanDown * q11EdgeS002G016082P00AtanDown) = N3.frac (7511407506466172884129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P00AtanDown ^ 2) = (q11EdgeS002G016082P00AtanDown * q11EdgeS002G016082P00AtanDown) := pow_two q11EdgeS002G016082P00AtanDown
  have hBridge10 : (q11EdgeS002G016082P00AtanDown ^ 2) = N3.frac (7511407506466172884129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7511407506466172884129 : Int) * (7511407506466172884129 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (56421242728196369038097794902445150060088641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P00AtanP1 * (q11EdgeS002G016082P00AtanDown ^ 2)) = N3.frac (56421242728196369038097794902445150060088641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56421242728196369038097794902445150060088641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (56421242728196369038097794902445150060088641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082P00AtanP1 * (q11EdgeS002G016082P00AtanDown ^ 2)) = q11EdgeS002G016082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P00AtanDown ^ 2) 1 q11EdgeS002G016082P00AtanP1 q11EdgeS002G016082P00AtanP2 q11EdgeS002G016082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_95da649def73a6bb : q11EdgeS002G016082P00AtanP3 = N3.frac (423802946152724177683459446377030724444274138830479065428362078689) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G016082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P00AtanP3_exact : (q11EdgeS002G016082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G016082P00AtanP3 := by
  have hBridge1 : q11EdgeS002G016082P00AtanP3 = N3.frac (423802946152724177683459446377030724444274138830479065428362078689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_95da649def73a6bb
  have hBridge2 : q11EdgeS002G016082P00AtanP2 = N3.frac (56421242728196369038097794902445150060088641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fb7480ed9e0d43f6
  have hBridge3 : q11EdgeS002G016082P00AtanDown = N3.frac (86668376623) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86668376623 : Int) * (86668376623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7511407506466172884129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G016082P00AtanDown * q11EdgeS002G016082P00AtanDown) = N3.frac (7511407506466172884129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P00AtanDown ^ 2) = (q11EdgeS002G016082P00AtanDown * q11EdgeS002G016082P00AtanDown) := pow_two q11EdgeS002G016082P00AtanDown
  have hBridge10 : (q11EdgeS002G016082P00AtanDown ^ 2) = N3.frac (7511407506466172884129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (56421242728196369038097794902445150060088641 : Int) * (7511407506466172884129 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (423802946152724177683459446377030724444274138830479065428362078689 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P00AtanP2 * (q11EdgeS002G016082P00AtanDown ^ 2)) = N3.frac (423802946152724177683459446377030724444274138830479065428362078689) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (423802946152724177683459446377030724444274138830479065428362078689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (423802946152724177683459446377030724444274138830479065428362078689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082P00AtanP2 * (q11EdgeS002G016082P00AtanDown ^ 2)) = q11EdgeS002G016082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P00AtanDown ^ 2) 2 q11EdgeS002G016082P00AtanP2 q11EdgeS002G016082P00AtanP3 q11EdgeS002G016082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f15f34d6f801462a : q11EdgeS002G016082P00AtanP4 = N3.frac (3183356630994051652309597691983961237719128477886380049672996200091813284692944777226881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G016082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P00AtanP4_exact : (q11EdgeS002G016082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G016082P00AtanP4 := by
  have hBridge1 : q11EdgeS002G016082P00AtanP4 = N3.frac (3183356630994051652309597691983961237719128477886380049672996200091813284692944777226881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f15f34d6f801462a
  have hBridge2 : q11EdgeS002G016082P00AtanP3 = N3.frac (423802946152724177683459446377030724444274138830479065428362078689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_95da649def73a6bb
  have hBridge3 : q11EdgeS002G016082P00AtanDown = N3.frac (86668376623) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86668376623 : Int) * (86668376623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7511407506466172884129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G016082P00AtanDown * q11EdgeS002G016082P00AtanDown) = N3.frac (7511407506466172884129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P00AtanDown ^ 2) = (q11EdgeS002G016082P00AtanDown * q11EdgeS002G016082P00AtanDown) := pow_two q11EdgeS002G016082P00AtanDown
  have hBridge10 : (q11EdgeS002G016082P00AtanDown ^ 2) = N3.frac (7511407506466172884129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (423802946152724177683459446377030724444274138830479065428362078689 : Int) * (7511407506466172884129 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3183356630994051652309597691983961237719128477886380049672996200091813284692944777226881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P00AtanP3 * (q11EdgeS002G016082P00AtanDown ^ 2)) = N3.frac (3183356630994051652309597691983961237719128477886380049672996200091813284692944777226881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3183356630994051652309597691983961237719128477886380049672996200091813284692944777226881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3183356630994051652309597691983961237719128477886380049672996200091813284692944777226881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082P00AtanP3 * (q11EdgeS002G016082P00AtanDown ^ 2)) = q11EdgeS002G016082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P00AtanDown ^ 2) 3 q11EdgeS002G016082P00AtanP3 q11EdgeS002G016082P00AtanP4 q11EdgeS002G016082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3771100a09e20157 : q11EdgeS002G016082P00AtanP5 = N3.frac (23911488893807586364391688190408965552716356962771776824450988088602591117718758478432158843346768514357071649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G016082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P00AtanP5_exact : (q11EdgeS002G016082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G016082P00AtanP5 := by
  have hBridge1 : q11EdgeS002G016082P00AtanP5 = N3.frac (23911488893807586364391688190408965552716356962771776824450988088602591117718758478432158843346768514357071649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3771100a09e20157
  have hBridge2 : q11EdgeS002G016082P00AtanP4 = N3.frac (3183356630994051652309597691983961237719128477886380049672996200091813284692944777226881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f15f34d6f801462a
  have hBridge3 : q11EdgeS002G016082P00AtanDown = N3.frac (86668376623) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86668376623 : Int) * (86668376623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7511407506466172884129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G016082P00AtanDown * q11EdgeS002G016082P00AtanDown) = N3.frac (7511407506466172884129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P00AtanDown ^ 2) = (q11EdgeS002G016082P00AtanDown * q11EdgeS002G016082P00AtanDown) := pow_two q11EdgeS002G016082P00AtanDown
  have hBridge10 : (q11EdgeS002G016082P00AtanDown ^ 2) = N3.frac (7511407506466172884129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3183356630994051652309597691983961237719128477886380049672996200091813284692944777226881 : Int) * (7511407506466172884129 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (23911488893807586364391688190408965552716356962771776824450988088602591117718758478432158843346768514357071649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P00AtanP4 * (q11EdgeS002G016082P00AtanDown ^ 2)) = N3.frac (23911488893807586364391688190408965552716356962771776824450988088602591117718758478432158843346768514357071649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23911488893807586364391688190408965552716356962771776824450988088602591117718758478432158843346768514357071649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (23911488893807586364391688190408965552716356962771776824450988088602591117718758478432158843346768514357071649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082P00AtanP4 * (q11EdgeS002G016082P00AtanDown ^ 2)) = q11EdgeS002G016082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P00AtanDown ^ 2) 4 q11EdgeS002G016082P00AtanP4 q11EdgeS002G016082P00AtanP5 q11EdgeS002G016082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a48e3a9f4e8a7077 : q11EdgeS002G016082P00AtanP6 = N3.frac (179608937167728828878679812141318187892727298766868481719747206142102334016949306926545928442675086309652992529688362028761027958721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G016082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P00AtanP6_exact : (q11EdgeS002G016082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G016082P00AtanP6 := by
  have hBridge1 : q11EdgeS002G016082P00AtanP6 = N3.frac (179608937167728828878679812141318187892727298766868481719747206142102334016949306926545928442675086309652992529688362028761027958721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a48e3a9f4e8a7077
  have hBridge2 : q11EdgeS002G016082P00AtanP5 = N3.frac (23911488893807586364391688190408965552716356962771776824450988088602591117718758478432158843346768514357071649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3771100a09e20157
  have hBridge3 : q11EdgeS002G016082P00AtanDown = N3.frac (86668376623) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86668376623 : Int) * (86668376623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7511407506466172884129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G016082P00AtanDown * q11EdgeS002G016082P00AtanDown) = N3.frac (7511407506466172884129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P00AtanDown ^ 2) = (q11EdgeS002G016082P00AtanDown * q11EdgeS002G016082P00AtanDown) := pow_two q11EdgeS002G016082P00AtanDown
  have hBridge10 : (q11EdgeS002G016082P00AtanDown ^ 2) = N3.frac (7511407506466172884129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23911488893807586364391688190408965552716356962771776824450988088602591117718758478432158843346768514357071649 : Int) * (7511407506466172884129 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (179608937167728828878679812141318187892727298766868481719747206142102334016949306926545928442675086309652992529688362028761027958721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P00AtanP5 * (q11EdgeS002G016082P00AtanDown ^ 2)) = N3.frac (179608937167728828878679812141318187892727298766868481719747206142102334016949306926545928442675086309652992529688362028761027958721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (179608937167728828878679812141318187892727298766868481719747206142102334016949306926545928442675086309652992529688362028761027958721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (179608937167728828878679812141318187892727298766868481719747206142102334016949306926545928442675086309652992529688362028761027958721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082P00AtanP5 * (q11EdgeS002G016082P00AtanDown ^ 2)) = q11EdgeS002G016082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P00AtanDown ^ 2) 5 q11EdgeS002G016082P00AtanP5 q11EdgeS002G016082P00AtanP6 q11EdgeS002G016082P00AtanP5_exact hBridge19
def q11EdgeS002G016082P00AtanSeries : QI := ⟨((12162087356511834277029000448990331265230335173351852430690640890199977379719987387971985941818202300300880521773199744647098165424644047735200520912199518509977 : Rat) / (45045 * 2 ^ 520)), ((12162087356652561315734012693645800461981652825818257243730971987269690711990588308852637491144019075039876362031758263734187950865700563227259355800982237226087 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G016082P00AtanShifted : QI := ⟨((12162087356511834277029000448990331265230335173351852430690640890199977379719987387971985941818202300300880521773199744647098165424644047735200520912199518509977 : Rat) / (45045 * 2 ^ 520)), ((12162087356652561315734012693645800461981652825818257243730971987269690711990588308852637491144019075039876362031758263734187950865700563227259355800982237226087 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G016082P00AtanPositive : QI := ⟨((4400301188773524836973177773011781312212957698768550510023239525269717623494590547409144943447295221704198074969167514791656821201960370130705510945539459218519238127337405557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4400301188776208992236660329758396292591675444667807372791795841260301068331894375404029120294108143550752785124512412446370844149417295591859766521909713911883448118047343499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G016082P00AtanValue : QI := ⟨((1640619281949 : Rat) / 1099511627776), ((1640619281951 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e0344cfb91e32d41 : q11EdgeS002G016082P00AtanSeries.lo = N3.frac (12162087356511834277029000448990331265230335173351852430690640890199977379719987387971985941818202300300880521773199744647098165424644047735200520912199518509977) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G016082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e1624b0423af91d0 : q11EdgeS002G016082P00AtanSeries.hi = N3.frac (12162087356652561315734012693645800461981652825818257243730971987269690711990588308852637491144019075039876362031758263734187950865700563227259355800982237226087) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G016082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P00AtanSeries_exact : atser q11EdgeS002G016082P00AtanRatio = q11EdgeS002G016082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G016082P00AtanRatio q11EdgeS002G016082P00AtanDown q11EdgeS002G016082P00AtanUp q11EdgeS002G016082P00AtanH0 q11EdgeS002G016082P00AtanP6 q11EdgeS002G016082P00AtanSeries
    q11EdgeS002G016082P00AtanDown_exact q11EdgeS002G016082P00AtanUp_exact q11EdgeS002G016082P00AtanH0_exact q11EdgeS002G016082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082P00AtanDown = N3.frac (86668376623) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G016082P00AtanUp = N3.frac (5416773539) (68719476736) := rfl
  have hBridge6 : q11EdgeS002G016082P00AtanH0 = N3.frac (8929033475269967031767549193695170368264343134266288355077407748758613072741290156472939439445187309020942045603641912484453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cc47d342578c4ec6
  have hBridge7 : q11EdgeS002G016082P00AtanP6 = N3.frac (179608937167728828878679812141318187892727298766868481719747206142102334016949306926545928442675086309652992529688362028761027958721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a48e3a9f4e8a7077
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (86668376623 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86668376623 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G016082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (86668376623 : Int) * (8929033475269967031767549193695170368264343134266288355077407748758613072741290156472939439445187309020942045603641912484453 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (773864836114072059310023358908853002532883697582294935930167929087950038503473430324119316645705995863006890602632478651630578236142219 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G016082P00AtanDown * q11EdgeS002G016082P00AtanH0) = N3.frac (773864836114072059310023358908853002532883697582294935930167929087950038503473430324119316645705995863006890602632478651630578236142219) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (86668376623 : Int) * (179608937167728828878679812141318187892727298766868481719747206142102334016949306926545928442675086309652992529688362028761027958721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (15566415011309465062792140733690652807966768252160401047995241598275743941588306998208705122776972245904036757002036469128633129191064525379183 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G016082P00AtanDown * q11EdgeS002G016082P00AtanP6) = N3.frac (15566415011309465062792140733690652807966768252160401047995241598275743941588306998208705122776972245904036757002036469128633129191064525379183) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (15566415011309465062792140733690652807966768252160401047995241598275743941588306998208705122776972245904036757002036469128633129191064525379183 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (15566415011309465062792140733690652807966768252160401047995241598275743941588306998208705122776972245904036757002036469128633129191064525379183 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G016082P00AtanDown * q11EdgeS002G016082P00AtanP6) / (13 : Rat)) = N3.frac (15566415011309465062792140733690652807966768252160401047995241598275743941588306998208705122776972245904036757002036469128633129191064525379183) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((773864836114072059310023358908853002532883697582294935930167929087950038503473430324119316645705995863006890602632478651630578236142219 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (15566415011309465062792140733690652807966768252160401047995241598275743941588306998208705122776972245904036757002036469128633129191064525379183 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12162087356511834277029000448990331265230335173351852430690640890199977379719987387971985941818202300300880521773199744647098165424644047735200520912199518509977 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G016082P00AtanDown * q11EdgeS002G016082P00AtanH0) - ((q11EdgeS002G016082P00AtanDown * q11EdgeS002G016082P00AtanP6) / (13 : Rat))) = N3.frac (12162087356511834277029000448990331265230335173351852430690640890199977379719987387971985941818202300300880521773199744647098165424644047735200520912199518509977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((773864836114072059310023358908853002532883697582294935930167929087950038503473430324119316645705995863006890602632478651630578236142219 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (15566415011309465062792140733690652807966768252160401047995241598275743941588306998208705122776972245904036757002036469128633129191064525379183 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12162087356511942152285028823583216414765619649575811640394628361779239986744263438877501148785699886627381366190863859621824189537375109162785814989360396248167 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G016082P00AtanDown * q11EdgeS002G016082P00AtanH0) + ((q11EdgeS002G016082P00AtanDown * q11EdgeS002G016082P00AtanP6) / (13 : Rat))) = N3.frac (12162087356511942152285028823583216414765619649575811640394628361779239986744263438877501148785699886627381366190863859621824189537375109162785814989360396248167) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5416773539 : Int) * 1099511627776 - (86668376623 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G016082P00AtanUp - q11EdgeS002G016082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((12162087356511942152285028823583216414765619649575811640394628361779239986744263438877501148785699886627381366190863859621824189537375109162785814989360396248167 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12162087356652561315734012693645800461981652825818257243730971987269690711990588308852637491144019075039876362031758263734187950865700563227259355800982237226087 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G016082P00AtanDown * q11EdgeS002G016082P00AtanH0) + ((q11EdgeS002G016082P00AtanDown * q11EdgeS002G016082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G016082P00AtanUp - q11EdgeS002G016082P00AtanDown)) = N3.frac (12162087356652561315734012693645800461981652825818257243730971987269690711990588308852637491144019075039876362031758263734187950865700563227259355800982237226087) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G016082P00AtanSeries.lo = N3.frac (12162087356511834277029000448990331265230335173351852430690640890199977379719987387971985941818202300300880521773199744647098165424644047735200520912199518509977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e0344cfb91e32d41
  have hBridge52 : q11EdgeS002G016082P00AtanSeries.hi = N3.frac (12162087356652561315734012693645800461981652825818257243730971987269690711990588308852637491144019075039876362031758263734187950865700563227259355800982237226087) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e1624b0423af91d0
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (12162087356511834277029000448990331265230335173351852430690640890199977379719987387971985941818202300300880521773199744647098165424644047735200520912199518509977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12162087356511834277029000448990331265230335173351852430690640890199977379719987387971985941818202300300880521773199744647098165424644047735200520912199518509977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G016082P00AtanDown * q11EdgeS002G016082P00AtanH0) - ((q11EdgeS002G016082P00AtanDown * q11EdgeS002G016082P00AtanP6) / (13 : Rat))) = q11EdgeS002G016082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (12162087356652561315734012693645800461981652825818257243730971987269690711990588308852637491144019075039876362031758263734187950865700563227259355800982237226087 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12162087356652561315734012693645800461981652825818257243730971987269690711990588308852637491144019075039876362031758263734187950865700563227259355800982237226087 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G016082P00AtanDown * q11EdgeS002G016082P00AtanH0) + ((q11EdgeS002G016082P00AtanDown * q11EdgeS002G016082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G016082P00AtanUp - q11EdgeS002G016082P00AtanDown)) = q11EdgeS002G016082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_bbaa78f3fde6063b : q11EdgeS002G016082P00AtanShifted.lo = N3.frac (12162087356511834277029000448990331265230335173351852430690640890199977379719987387971985941818202300300880521773199744647098165424644047735200520912199518509977) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G016082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ca09f2e0a37115ef : q11EdgeS002G016082P00AtanShifted.hi = N3.frac (12162087356652561315734012693645800461981652825818257243730971987269690711990588308852637491144019075039876362031758263734187950865700563227259355800982237226087) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G016082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P00AtanShifted_exact : atanS q11EdgeS002G016082P00AtanReduced = q11EdgeS002G016082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G016082P00AtanReduced q11EdgeS002G016082P00AtanRatio q11EdgeS002G016082P00AtanIndex q11EdgeS002G016082P00AtanSeries q11EdgeS002G016082P00AtanShifted
    q11EdgeS002G016082P00AtanIndex_exact q11EdgeS002G016082P00AtanRatio_exact q11EdgeS002G016082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082P00AtanSeries.lo = N3.frac (12162087356511834277029000448990331265230335173351852430690640890199977379719987387971985941818202300300880521773199744647098165424644047735200520912199518509977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e0344cfb91e32d41
  have hBridge5 : q11EdgeS002G016082P00AtanSeries.hi = N3.frac (12162087356652561315734012693645800461981652825818257243730971987269690711990588308852637491144019075039876362031758263734187950865700563227259355800982237226087) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e1624b0423af91d0
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (12162087356511834277029000448990331265230335173351852430690640890199977379719987387971985941818202300300880521773199744647098165424644047735200520912199518509977 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12162087356511834277029000448990331265230335173351852430690640890199977379719987387971985941818202300300880521773199744647098165424644047735200520912199518509977 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G016082P00AtanSeries.lo) = N3.frac (12162087356511834277029000448990331265230335173351852430690640890199977379719987387971985941818202300300880521773199744647098165424644047735200520912199518509977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (12162087356652561315734012693645800461981652825818257243730971987269690711990588308852637491144019075039876362031758263734187950865700563227259355800982237226087 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12162087356652561315734012693645800461981652825818257243730971987269690711990588308852637491144019075039876362031758263734187950865700563227259355800982237226087 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G016082P00AtanSeries.hi) = N3.frac (12162087356652561315734012693645800461981652825818257243730971987269690711990588308852637491144019075039876362031758263734187950865700563227259355800982237226087) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G016082P00AtanShifted.lo = N3.frac (12162087356511834277029000448990331265230335173351852430690640890199977379719987387971985941818202300300880521773199744647098165424644047735200520912199518509977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bbaa78f3fde6063b
  have hBridge17 : q11EdgeS002G016082P00AtanShifted.hi = N3.frac (12162087356652561315734012693645800461981652825818257243730971987269690711990588308852637491144019075039876362031758263734187950865700563227259355800982237226087) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ca09f2e0a37115ef
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (12162087356511834277029000448990331265230335173351852430690640890199977379719987387971985941818202300300880521773199744647098165424644047735200520912199518509977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12162087356511834277029000448990331265230335173351852430690640890199977379719987387971985941818202300300880521773199744647098165424644047735200520912199518509977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G016082P00AtanSeries.lo) = q11EdgeS002G016082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (12162087356652561315734012693645800461981652825818257243730971987269690711990588308852637491144019075039876362031758263734187950865700563227259355800982237226087 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12162087356652561315734012693645800461981652825818257243730971987269690711990588308852637491144019075039876362031758263734187950865700563227259355800982237226087 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G016082P00AtanSeries.hi) = q11EdgeS002G016082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G016082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c84bcb96c8b18eb9 : q11EdgeS002G016082P00AtanPositive.lo = N3.frac (4400301188773524836973177773011781312212957698768550510023239525269717623494590547409144943447295221704198074969167514791656821201960370130705510945539459218519238127337405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G016082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9769941cb99e7c99 : q11EdgeS002G016082P00AtanPositive.hi = N3.frac (4400301188776208992236660329758396292591675444667807372791795841260301068331894375404029120294108143550752785124512412446370844149417295591859766521909713911883448118047343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G016082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P00AtanPositive_exact : atanP q11EdgeS002G016082P00AtanMagnitude = q11EdgeS002G016082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G016082P00AtanMagnitude q11EdgeS002G016082P00AtanReduced q11EdgeS002G016082P00AtanShifted q11EdgeS002G016082P00AtanPositive
    q11EdgeS002G016082P00AtanReduced_exact q11EdgeS002G016082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082P00AtanMagnitude = N3.frac (168296844525867806991) (13265902731250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13265902731250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13265902731249999999 rfl
  have hInt7 : (1 : Int) * 13265902731250000000 < (168296844525867806991 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 155030941794617806990 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G016082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G016082P00AtanShifted.lo = N3.frac (12162087356511834277029000448990331265230335173351852430690640890199977379719987387971985941818202300300880521773199744647098165424644047735200520912199518509977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bbaa78f3fde6063b
  have hBridge24 : q11EdgeS002G016082P00AtanShifted.hi = N3.frac (12162087356652561315734012693645800461981652825818257243730971987269690711990588308852637491144019075039876362031758263734187950865700563227259355800982237226087) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ca09f2e0a37115ef
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (12162087356652561315734012693645800461981652825818257243730971987269690711990588308852637491144019075039876362031758263734187950865700563227259355800982237226087 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4400301188773524836973177773011781312212957698768550510023239525269717623494590547409144943447295221704198074969167514791656821201960370130705510945539459218519238127337405557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G016082P00AtanShifted.hi) = N3.frac (4400301188773524836973177773011781312212957698768550510023239525269717623494590547409144943447295221704198074969167514791656821201960370130705510945539459218519238127337405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (12162087356511834277029000448990331265230335173351852430690640890199977379719987387971985941818202300300880521773199744647098165424644047735200520912199518509977 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4400301188776208992236660329758396292591675444667807372791795841260301068331894375404029120294108143550752785124512412446370844149417295591859766521909713911883448118047343499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G016082P00AtanShifted.lo) = N3.frac (4400301188776208992236660329758396292591675444667807372791795841260301068331894375404029120294108143550752785124512412446370844149417295591859766521909713911883448118047343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G016082P00AtanPositive.lo = N3.frac (4400301188773524836973177773011781312212957698768550510023239525269717623494590547409144943447295221704198074969167514791656821201960370130705510945539459218519238127337405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c84bcb96c8b18eb9
  have hBridge46 : q11EdgeS002G016082P00AtanPositive.hi = N3.frac (4400301188776208992236660329758396292591675444667807372791795841260301068331894375404029120294108143550752785124512412446370844149417295591859766521909713911883448118047343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9769941cb99e7c99
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4400301188773524836973177773011781312212957698768550510023239525269717623494590547409144943447295221704198074969167514791656821201960370130705510945539459218519238127337405557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4400301188773524836973177773011781312212957698768550510023239525269717623494590547409144943447295221704198074969167514791656821201960370130705510945539459218519238127337405557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G016082P00AtanShifted.hi) = q11EdgeS002G016082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4400301188776208992236660329758396292591675444667807372791795841260301068331894375404029120294108143550752785124512412446370844149417295591859766521909713911883448118047343499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4400301188776208992236660329758396292591675444667807372791795841260301068331894375404029120294108143550752785124512412446370844149417295591859766521909713911883448118047343499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G016082P00AtanShifted.lo) = q11EdgeS002G016082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G016082P00AtanValue_exact : atanI q11EdgeS002G016082P00AtanArgument = q11EdgeS002G016082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G016082P00AtanArgument q11EdgeS002G016082P00AtanMagnitude q11EdgeS002G016082P00AtanPositive q11EdgeS002G016082P00AtanValue
    q11EdgeS002G016082P00AtanMagnitude_exact q11EdgeS002G016082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082P00AtanArgument = N3.frac (168296844525867806991) (13265902731250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13265902731250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13265902731249999999 rfl
  have hInt7 : (0 : Int) * 13265902731250000000 ≤ (168296844525867806991 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168296844525867806991 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G016082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G016082P00AtanPositive.lo = N3.frac (4400301188773524836973177773011781312212957698768550510023239525269717623494590547409144943447295221704198074969167514791656821201960370130705510945539459218519238127337405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c84bcb96c8b18eb9
  have hBridge10 : q11EdgeS002G016082P00AtanPositive.hi = N3.frac (4400301188776208992236660329758396292591675444667807372791795841260301068331894375404029120294108143550752785124512412446370844149417295591859766521909713911883448118047343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9769941cb99e7c99
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1640619281949 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4400301188773524836973177773011781312212957698768550510023239525269717623494590547409144943447295221704198074969167514791656821201960370130705510945539459218519238127337405557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 595502604004058006016082044945063809277983827212969966969595025355459185338603298432125210798667767428373040441773587900678043046493247314064014779538356160112748749737951232 rfl
  have hInt13 : (4400301188773524836973177773011781312212957698768550510023239525269717623494590547409144943447295221704198074969167514791656821201960370130705510945539459218519238127337405557 : Int) * 1099511627776 < ((1640619281949 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2353494994649576204678800552926920266953988992067227101875902168162347751842368008062212815377739287748860773288745280071525783375694903287679655725730482239887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G016082P00AtanPositive.lo) = N3.frac (1640619281949) 1099511627776 := root129_rdn_cert (1640619281949 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1640619281951 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4400301188776208992236660329758396292591675444667807372791795841260301068331894375404029120294108143550752785124512412446370844149417295591859766521909713911883448118047343499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 597764928305647934374127301223329474395473099327177842456319152859087653888651477362913881878301772594285473741994890660255650062320101316704163842855790265878453218101428223 rfl
  have hInt17 : (4400301188776208992236660329758396292591675444667807372791795841260301068331894375404029120294108143550752785124512412446370844149417295591859766521909713911883448118047343499 : Int) * 1099511627776 ≤ (1640619281951 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2351232670347986276320755296648654601836499719953019226389178040658719283292319829131424144298105282582948339988523977311948176359868049285039506662413048134121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G016082P00AtanPositive.hi) = N3.frac (1640619281951) 1099511627776 := root129_rup_cert (1640619281951 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G016082P00AtanValue.lo = N3.frac (1640619281949) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G016082P00AtanValue.hi = N3.frac (1640619281951) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1640619281949 : Int) * 1099511627776 = (1640619281949 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G016082P00AtanPositive.lo) = q11EdgeS002G016082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1640619281951 : Int) * 1099511627776 = (1640619281951 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G016082P00AtanPositive.hi) = q11EdgeS002G016082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G016082P00 : EV := ⟨⟨((-276432067309 : Rat) / 1099511627776), ((-276432067305 : Rat) / 1099511627776)⟩, ⟨((841162801999 : Rat) / 1099511627776), ((52572675125 : Rat) / 68719476736)⟩, ⟨((1640619281949 : Rat) / 1099511627776), ((1640619281951 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G016082P00AtU_exact : edge q11EdgeS002G016082P00U q11EdgeS002G016082Y = q11EdgeS002G016082P00 := by
  refine q11Edge082_exact q11EdgeS002G016082P00U q11EdgeS002G016082Y q11EdgeS002G016082P00LogArgument q11EdgeS002G016082P00AtanArgument q11EdgeS002G016082P00LogValue q11EdgeS002G016082P00AtanValue q11EdgeS002G016082P00
    q11EdgeS002G016082P00LogArgument_exact q11EdgeS002G016082P00AtanArgument_exact q11EdgeS002G016082P00LogValue_exact q11EdgeS002G016082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082P00U = N3.frac (168296844525867806991) (78554548910875045000) := rfl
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
  have hInt18 : (0 : Int) * 78554548910875045000 ≤ (168296844525867806991 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168296844525867806991 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G016082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15710909782175009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15710909782175008 rfl
  have hInt22 : (0 : Int) * 15710909782175009 ≤ (2653180546250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2653180546250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G016082P00LogValue.lo = N3.frac (841162801999) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G016082P00LogValue.hi = N3.frac (52572675125) (34359738368) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (841162801999 : Int) * (1099511627776 : Int) = (841162801999 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P00LogValue.lo) = N3.frac (841162801999) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (52572675125 : Int) * (68719476736 : Int) = (52572675125 : Int) * 2 * 34359738368 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P00LogValue.hi) = N3.frac (52572675125) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G016082P00AtanValue.lo = N3.frac (1640619281949) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G016082P00AtanValue.hi = N3.frac (1640619281951) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((841162801999 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-258348825777 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P00LogValue.lo) - (1 : Rat)) = N3.frac (-258348825777) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (86371639942205628676487249920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (168296844525867806991 : Int) * (-258348825777 : Int) * (86371639942205628676487249920000 : Int) = (-43479292165232278238050921607007 : Int) * 78554548910875045000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G016082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P00LogValue.lo) - (1 : Rat))) = N3.frac (-43479292165232278238050921607007) (86371639942205628676487249920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1079645499277570358456090624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2653180546250000 : Int) * (1640619281949 : Int) * (1079645499277570358456090624 : Int) = (272053697666858161540078125 : Int) * 15710909782175009 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G016082Y * q11EdgeS002G016082P00AtanValue.lo) = N3.frac (272053697666858161540078125) (1079645499277570358456090624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (86371639942205628676487249920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1079645499277570358456090624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (86371639942205628676487249920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-43479292165232278238050921607007 : Int) * 1079645499277570358456090624 + (272053697666858161540078125 : Int) * 86371639942205628676487249920000) * (86371639942205628676487249920000 : Int) = (-21714996351883625314844671607007 : Int) * 86371639942205628676487249920000 * 1079645499277570358456090624 := rfl
  have hBridge57 : ((q11EdgeS002G016082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082P00AtanValue.lo)) = N3.frac (-21714996351883625314844671607007) (86371639942205628676487249920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((52572675125 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-16146801611 : Int) * 68719476736 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P00LogValue.hi) - (1 : Rat)) = N3.frac (-16146801611) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5398227496387851792280453120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (168296844525867806991 : Int) * (-16146801611 : Int) * (5398227496387851792280453120000 : Int) = (-2717455760316498837095315862501 : Int) * 78554548910875045000 * 68719476736 := rfl
  have hBridge67 : (q11EdgeS002G016082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P00LogValue.hi) - (1 : Rat))) = N3.frac (-2717455760316498837095315862501) (5398227496387851792280453120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1079645499277570358456090624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2653180546250000 : Int) * (1640619281951 : Int) * (1079645499277570358456090624 : Int) = (272053697667189809108359375 : Int) * 15710909782175009 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G016082Y * q11EdgeS002G016082P00AtanValue.hi) = N3.frac (272053697667189809108359375) (1079645499277570358456090624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5398227496387851792280453120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1079645499277570358456090624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5398227496387851792280453120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2717455760316498837095315862501 : Int) * 1079645499277570358456090624 + (272053697667189809108359375 : Int) * 5398227496387851792280453120000) * (5398227496387851792280453120000 : Int) = (-1357187271980549791553518987501 : Int) * 5398227496387851792280453120000 * 1079645499277570358456090624 := rfl
  have hBridge77 : ((q11EdgeS002G016082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082P00AtanValue.hi)) = N3.frac (-1357187271980549791553518987501) (5398227496387851792280453120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (86371639942205628676487249920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-276432067309 : Int) * 86371639942205628676487249920000 ≤ (-21714996351883625314844671607007 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83032662572438680345308527853568 rfl
  have hInt80 : (-21714996351883625314844671607007 : Int) * 1099511627776 < ((-276432067309 : Int)+1) * 86371639942205628676487249920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3338977369766948331178722066431 rfl
  have hBridge81 : (rdn ((q11EdgeS002G016082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082P00AtanValue.lo))) = N3.frac (-276432067309) 1099511627776 := root129_rdn_cert (-276432067309 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5398227496387851792280453120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-276432067305 : Int)-1) * 5398227496387851792280453120000 < (-1357187271980549791553518987501 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2383381801995790327869786292223 rfl
  have hInt84 : (-1357187271980549791553518987501 : Int) * 1099511627776 ≤ (-276432067305 : Int) * 5398227496387851792280453120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3014845694392061464410666827776 rfl
  have hBridge85 : (rup ((q11EdgeS002G016082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082P00AtanValue.hi))) = N3.frac (-276432067305) 1099511627776 := root129_rup_cert (-276432067305 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G016082P00.g.lo = N3.frac (-276432067309) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-276432067309 : Int) * 1099511627776 = (-276432067309 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G016082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082P00AtanValue.lo))) = q11EdgeS002G016082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G016082P00.g.hi = N3.frac (-276432067305) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-276432067305 : Int) * 1099511627776 = (-276432067305 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G016082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082P00AtanValue.hi))) = q11EdgeS002G016082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G016082P00.l.lo = N3.frac (841162801999) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (841162801999 : Int) * 1099511627776 = (841162801999 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P00LogValue.lo) = q11EdgeS002G016082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G016082P00.l.hi = N3.frac (52572675125) (68719476736) := rfl
  have hInt102 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (52572675125 : Int) * 68719476736 = (52572675125 : Int) * 68719476736 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P00LogValue.hi) = q11EdgeS002G016082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G016082P00.a.lo = N3.frac (1640619281949) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1640619281949 : Int) * 1099511627776 = (1640619281949 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G016082P00AtanValue.lo = q11EdgeS002G016082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G016082P00.a.hi = N3.frac (1640619281951) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1640619281951 : Int) * 1099511627776 = (1640619281951 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G016082P00AtanValue.hi = q11EdgeS002G016082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G016082P00_exact : edge (q11EdgeS002G016082X - pinnedEdge 0) q11EdgeS002G016082Y = q11EdgeS002G016082P00 := by
  rw [q11EdgeS002G016082P00U_exact]
  exact q11EdgeS002G016082P00AtU_exact

end Li2Lean.P0.Q11Data
end
